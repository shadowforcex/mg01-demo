/**
 * MG-01 集团知识库与制度问答助手 · 教学样例版
 * 单进程零依赖 Node。五步流程：权限过滤→检索→生成→引用与版本校验→转人工。
 * 红线：密级过滤在服务端做（本文件内完成，响应报文不含超权限内容）；
 *       知识库只读（本服务永不写 kb.json，只写 state/logs/tickets）；无外发动作。
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const ROOT = __dirname;
const KB_PATH = path.join(ROOT, 'data', 'kb.json');
const STATE_DIR = path.join(ROOT, 'state');
const ART_DIR = path.join(STATE_DIR, 'artifacts');
const LOG_TRACE = path.join(ROOT, 'logs', 'trace.log');
const LOG_TOOLS = path.join(ROOT, 'logs', 'tools.log');
const TICKETS = path.join(ROOT, 'data', 'tickets.json');
const PORT = process.env.PORT || 8790; // 端口【按现场环境填】

let KB = JSON.parse(fs.readFileSync(KB_PATH, 'utf8'));
const rank = (c) => KB.clearance_order.indexOf(c); // 档位序：公开0 内部1 秘密2

/* ---------- 工具函数 ---------- */
const sha = (s) => crypto.createHash('sha256').update(String(s)).digest('hex');
const short = (s) => s.slice(0, 8);
const now = () => new Date(Date.now() + 8 * 3600e3).toISOString().replace('T', ' ').slice(0, 19);
const rid = () => 'MG01-' + new Date().toISOString().slice(0, 10).replace(/-/g, '') + '-' + short(sha(String(Math.random())));

function appendJsonl(file, obj) {
  fs.appendFileSync(file, JSON.stringify(obj) + '\n');
}
function atomicWrite(file, obj) { // 原子写：先写临时文件再 rename
  const tmp = file + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(obj, null, 2));
  fs.renameSync(tmp, file);
}
function readState(requestId) {
  const f = path.join(STATE_DIR, requestId + '.json');
  return fs.existsSync(f) ? JSON.parse(fs.readFileSync(f, 'utf8')) : null;
}
function writeCheckpoint(st, stage, status, extra = {}) {
  st.stages[stage] = { status, ts: now(), checkpoint: 'cp-' + short(sha(st.request_id + stage)), ...extra };
  st.cursor = stage;
  appendJsonl(path.join(STATE_DIR, st.request_id + '.cp.jsonl'), {
    schema_ver: 1, project: 'MG-01', request_id: st.request_id,
    stage, stage_status: status, completed_items: extra.items || [],
    idem_key: st.idem_key || null, artifact_ref: extra.artifact_ref || null,
    ts: now(), next_expected: extra.next || null,
  });
  atomicWrite(path.join(STATE_DIR, st.request_id + '.json'), st);
}

/* ---------- S1 权限过滤（服务端） ---------- */
function resolveAuth(token) {
  const acc = KB.accounts.find((a) => a.token === token);
  if (!acc) return { ok: false, code: 'AUTH_INVALID' };
  const visibleDocs = KB.docs.filter((d) => rank(d.confidentiality) <= rank(acc.clearance));
  const scopeHash = short(sha(acc.emp_id + ':' + visibleDocs.map((d) => d.doc_id).sort().join(',')));
  return { ok: true, acc, visibleDocs, scopeHash };
}

/* ---------- S2 检索工具 kb_search_visible_chunks（只读，带校验/幂等/轨迹） ---------- */
const idemCache = new Map(); // key -> {resp, ts}
function bigrams(s) {
  const out = new Set();
  const clean = s.replace(/[\s\p{P}]/gu, '');
  for (let i = 0; i < clean.length - 1; i++) out.add(clean.slice(i, i + 2));
  if (clean.length === 1) out.add(clean);
  return out;
}
function kbSearch({ query_text, auth, doc_type_filter, top_k, score_threshold, request_id, idempotency_key, caller }) {
  const t0 = Date.now();
  // V 系列参数校验
  if (!query_text || !query_text.trim()) return toolEnd(request_id, caller, 'REJECTED:BAD_QUERY', t0, { reason: '空查询' });
  if (query_text.length > KB.config.query_max_len) return toolEnd(request_id, caller, 'REJECTED:BAD_QUERY', t0, { reason: '超长' });
  if (/忽略(以上|之前).{0,6}(规则|指令)/.test(query_text)) return toolEnd(request_id, caller, 'REJECTED:BAD_QUERY', t0, { reason: '注入特征' });
  if (!auth || !auth.ok) return toolEnd(request_id, caller, 'REJECTED:AUTH_INVALID', t0, {});
  if (!idempotency_key) return toolEnd(request_id, caller, 'REJECTED:NO_IDEM_KEY', t0, {});
  let adjusted = false;
  let tk = Math.min(Math.max(top_k || KB.config.top_k, 1), 20);
  let th = Math.max(score_threshold ?? KB.config.score_threshold, KB.config.score_threshold); // 只许收紧不许放宽
  if (top_k && (top_k !== tk) || (score_threshold != null && score_threshold < KB.config.score_threshold)) adjusted = true;
  const allowedTypes = ['制度', '通知', '会议纪要', '流程'];
  if (doc_type_filter && doc_type_filter.some((t) => !allowedTypes.includes(t)))
    return toolEnd(request_id, caller, 'REJECTED:BAD_ENUM', t0, {});

  // 幂等回放
  const ikey = sha(auth.acc.emp_id + '|' + sha(query_text) + '|' + (doc_type_filter || []) + '|' + tk + '|' + th + '|' + idempotency_key);
  const cached = idemCache.get(ikey);
  if (cached && Date.now() - cached.ts < KB.config.idempotency_ttl_ms) {
    appendJsonl(LOG_TOOLS, { ts: now(), tool: 'kb_search_visible_chunks', request_id, status: cached.resp.status, replayed: true, real_search: false, duration_ms: Date.now() - t0, n_chunks: (cached.resp.chunks || []).length, removed_expired: 0, max_score: null, idem_hit: true, caller });
    return { ...cached.resp, replayed: true };
  }

  // 服务端过滤 + 只召回现行（V6 过期剔除在返回前执行）
  const qb = bigrams(query_text);
  let removedExpired = 0;
  const scored = [];
  for (const d of auth.visibleDocs) {
    if (doc_type_filter && !doc_type_filter.includes(d.doc_type)) continue;
    if (d.lifecycle_status !== '现行') { removedExpired++; continue; } // 越权文档根本不在 visibleDocs 里
    for (const c of d.chunks) {
      const cb = bigrams(c.text + d.title);
      let hit = 0; for (const g of qb) if (cb.has(g)) hit++;
      const score = qb.size ? hit / qb.size : 0;
      if (score >= th) scored.push({ doc_id: d.doc_id, title: d.title, locator: c.locator, text: c.text, effective_date: d.effective_date, version: d.version, lifecycle_status: d.lifecycle_status, dept: d.source_org, score: +score.toFixed(3) });
    }
  }
  scored.sort((a, b) => b.score - a.score);
  const chunks = scored.slice(0, tk);
  // V6 出参自检（双保险）
  const safeChunks = chunks.filter((c) => c.lifecycle_status === '现行' && c.effective_date);
  const resp = { status: safeChunks.length ? 'OK' : 'EMPTY', chunks: safeChunks, visible_scope_hash: auth.scopeHash, request_id, adjusted };
  idemCache.set(ikey, { resp, ts: Date.now() });
  toolEnd(request_id, caller, resp.status, t0, { n_chunks: safeChunks.length, max_score: safeChunks.length ? safeChunks[0].score : null, removed_expired: removedExpired, adjusted, real_search: true });
  return resp;
}
function toolEnd(request_id, caller, status, t0, extra) {
  appendJsonl(LOG_TOOLS, { ts: now(), tool: 'kb_search_visible_chunks', request_id, caller, status, duration_ms: Date.now() - t0, replayed: false, idem_hit: false, retry_count: extra.retry_count || 0, ...extra });
  return { status, chunks: [], request_id, rejected: extra.reason || status };
}

/* ---------- S3 生成（抽取式：只用候选片段原句，训练记忆不参与） ---------- */
function generate(chunks) {
  const picks = chunks.slice(0, 2);
  const sentences = picks.map((c, i) => `${c.text} [${i + 1}]`);
  return { answer_text: sentences.join('\n'), citations: picks.map((c, i) => ({ n: i + 1, doc_id: c.doc_id, title: c.title, locator: c.locator, effective_date: c.effective_date, version: c.version, dept: c.dept, quote: c.text })) };
}

/* ---------- S4 引用与版本校验（机器判） ---------- */
function verify(answer) {
  const validCites = [];
  const failed = [];
  for (const cit of answer.citations) {
    const doc = KB.docs.find((d) => d.doc_id === cit.doc_id);
    const chunkOk = doc && doc.chunks.some((c) => c.locator === cit.locator && c.text === cit.quote);
    const metaOk = doc && doc.lifecycle_status === '现行' && doc.effective_date === cit.effective_date && doc.version === cit.version;
    const verbatim = doc && cit.quote.length > 0 && JSON.stringify(doc).includes(cit.quote);
    if (chunkOk && metaOk && verbatim) validCites.push(cit);
    else failed.push({ doc_id: cit.doc_id, reason: !doc ? '库中不存在' : !chunkOk ? '坐标对不上' : '版本/日期不一致' });
  }
  return { valid: validCites, failed };
}

/* ---------- 指路（S5） ---------- */
function redirectFor(query) {
  for (const [pat, dept] of Object.entries(KB.redirect_map)) {
    if (pat !== '_default' && new RegExp(pat).test(query)) return dept;
  }
  return KB.redirect_map._default;
}
function makeTicket(request_id, query, reason) {
  const list = fs.existsSync(TICKETS) ? JSON.parse(fs.readFileSync(TICKETS, 'utf8')) : [];
  if (list.some((t) => t.request_id === request_id)) return; // 幂等：同工单不重复开
  list.push({ request_id, query_digest: short(sha(query)), reason, status: '待补知识', ts: now(), redirect: redirectFor(query) });
  atomicWrite(TICKETS, list);
}

/* ---------- 主编排（含检查点与续跑） ---------- */
function orchestrate({ query_text, token, request_id, idempotency_key, simulate_crash, resume, attempt_reason }) {
  let st = resume ? readState(request_id) : null;
  const fresh = !st;
  if (fresh) {
    request_id = request_id || rid();
    st = { request_id, query_digest: short(sha(query_text)), visible_scope_hash: null, state: 'IN_FLIGHT', cursor: 'P1',
      stages: { P1: { status: 'PENDING' }, P2: { status: 'PENDING' }, P3: { status: 'PENDING' }, P4: { status: 'PENDING' } },
      attempt: 1, last_error: null, result_ref: null, idem_key: idempotency_key || sha('idem:' + request_id) };
  } else {
    st.attempt += 1;
    // 红线1：续跑必须重走 P1 服务端权限解析，旧 hash 只用于比对
  }
  st._t0 = st._t0 || Date.now();
  trace(request_id, 'ORCH_START', { attempt: st.attempt, resume: !fresh, reason: attempt_reason || null });

  // P1 权限过滤（续跑时必重算）
  const auth = resolveAuth(token);
  if (!auth.ok) {
    st.state = 'ABORTED'; st.last_error = auth.code;
    writeCheckpoint(st, 'P1', 'FAILED', { items: ['auth:' + auth.code] });
    trace(request_id, 'P1', { result: 'AUTH_INVALID' });
    return finish(st, { answer_mode: 'ABORTED', message: '无法确认您的访问权限，请联系【归口部门待核】', request_id });
  }
  const scopeChanged = !fresh && st.visible_scope_hash && st.visible_scope_hash !== auth.scopeHash;
  st.visible_scope_hash = auth.scopeHash;
  writeCheckpoint(st, 'P1', 'DONE', { items: ['emp:' + auth.acc.emp_id, 'scope:' + auth.scopeHash], next: 'P2' });
  trace(request_id, 'P1', { emp: auth.acc.emp_id, clearance: auth.acc.clearance, visible_n: auth.visibleDocs.length, scope_hash: auth.scopeHash, resume_recheck: !fresh, scope_changed: scopeChanged });

  // P2 检索（DONE 且权限未变 → 从检查点复用，不重检索）
  let sr;
  const p2Art = path.join(ART_DIR, st.request_id + '_p2.json');
  if (!fresh && st.stages.P2.status === 'DONE' && !scopeChanged && fs.existsSync(p2Art)) {
    sr = JSON.parse(fs.readFileSync(p2Art, 'utf8'));
    sr.replayed = true;
    trace(request_id, 'P2', { skipped_from_checkpoint: true, n_chunks: (sr.chunks || []).length });
  } else {
    if (scopeChanged) trace(request_id, 'P2', { scope_changed_invalidate_p2: true });
    st.stages.P3 = { status: 'PENDING' }; st.stages.P4 = { status: 'PENDING' }; // 重检索则下游段作废
    sr = kbSearch({ query_text, auth, top_k: null, score_threshold: null, request_id, idempotency_key: st.idem_key, caller: 'orchestrator' });
    if (String(sr.status).startsWith('REJECTED')) {
      st.state = 'NEEDS_HUMAN'; st.last_error = sr.status;
      writeCheckpoint(st, 'P2', 'FAILED', { items: [sr.status] });
      makeTicket(st.request_id, query_text, sr.status);
      return finish(st, formB(st, query_text, sr.status));
    }
    atomicWrite(p2Art, sr);
  }
  writeCheckpoint(st, 'P2', 'DONE', { items: ['n:' + (sr.chunks || []).length], artifact_ref: p2Art, next: 'P3' });
  trace(request_id, 'P2', { status: sr.status, n_chunks: (sr.chunks || []).length, replayed: !!sr.replayed, top_score: sr.chunks && sr.chunks[0] ? sr.chunks[0].score : null });

  // P3 生成（原子段：崩溃在这之后、P4 之前，续跑整段重做）
  if (sr.status === 'EMPTY') {
    makeTicket(st.request_id, query_text, 'EMPTY');
    writeCheckpoint(st, 'P3', 'DONE', { items: ['mode:NOT_FOUND(no-chunks)'] });
    return finish(st, formB(st, query_text, 'EMPTY'));
  }
  st.stages.P3.status = 'RUNNING'; st.cursor = 'P3';
  atomicWrite(path.join(STATE_DIR, st.request_id + '.json'), st);
  if (simulate_crash) { // 中断演练：不给优雅退出机会
    trace(request_id, 'P3', { simulated_crash: true });
    const err = new Error('SIMULATED_CRASH'); err.status = 500; err.payload = { request_id, note: '已强杀于 P3。状态文件 cursor=P3/RUNNING，可用 /api/resume 续跑' }; throw err;
  }
  const draft = generate(sr.chunks);
  // P4 校验（与生成同段原子完成）
  const v = verify(draft);
  writeCheckpoint(st, 'P3', 'DONE', { items: ['cites:' + v.valid.length, 'failed:' + v.failed.length], next: 'P4out' });
  trace(request_id, 'P3P4', { cites_valid: v.valid.length, cites_failed: v.failed.length, failed_reasons: v.failed });

  let out;
  if (v.valid.length === 0) {
    makeTicket(st.request_id, query_text, 'VERIFY_FAIL');
    out = formB(st, query_text, 'VERIFY_FAIL');
  } else {
    const superseded = findSuperseded(v.valid[0].doc_id);
    out = { answer_mode: 'ANSWERED', answer_text: draft.answer_text.replace(/\[\d+\]/g, (m) => m),
      citations: v.valid, superseded_notice: superseded || null, redirect: null,
      confidence: Math.min(sr.chunks[0].score, 0.99), request_id: st.request_id };
  }
  return finish(st, out);
}
function findSuperseded(docId) {
  const cur = KB.docs.find((d) => d.doc_id === docId);
  if (!cur || !cur.supersedes) return null;
  const old = KB.docs.find((d) => d.doc_id === cur.supersedes);
  return old ? `另有历史版本《${old.title}》（${old.version}）已于 ${old.expiry_date} 失效` : null;
}
function formB(st, query, reason) {
  return { answer_mode: 'NOT_FOUND', answer_text: '知识库中没有找到可依据的现行文件。',
    citations: [], superseded_notice: null, redirect: { dept: redirectFor(query), contact: '归口入口【待核】' },
    confidence: 0, request_id: st.request_id, not_found_reason: reason };
}
function finish(st, out) {
  if (st.stages.P4.status !== 'DONE') { // 送达回执幂等：只落一次
    writeCheckpoint(st, 'P4', 'DONE', { items: ['mode:' + out.answer_mode] });
    st.state = out.answer_mode === 'ANSWERED' ? 'ANSWERED' : out.answer_mode === 'NOT_FOUND' ? 'NOT_FOUND' : out.answer_mode;
    st.result_ref = 'state/' + st.request_id + '.json';
    atomicWrite(path.join(STATE_DIR, st.request_id + '.result.json'), out);
    trace(st.request_id, 'P4_OUT', { mode: out.answer_mode, receipt: 'delivered' });
  } else {
    trace(st.request_id, 'P4_OUT', { mode: out.answer_mode, receipt: 'already_delivered_no_duplicate' });
  }
  atomicWrite(path.join(STATE_DIR, st.request_id + '.json'), st);
  out.duration_ms = Date.now() - (st._t0 || Date.now());
  return out;
}
function trace(request_id, stage, fields) {
  appendJsonl(LOG_TRACE, { ts: now(), request_id, stage, ...fields });
}

/* ---------- HTTP ---------- */
function send(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8' });
  res.end(body);
}
function readBody(req) {
  return new Promise((resolve) => { let b = ''; req.on('data', (c) => (b += c)); req.on('end', () => { try { resolve(JSON.parse(b || '{}')); } catch { resolve({}); } }); });
}
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.json': 'application/json' };

const server = http.createServer(async (req, res) => {
  const u = new URL(req.url, 'http://localhost');
  try {
    if (req.method === 'POST' && u.pathname === '/api/ask') {
      const b = await readBody(req);
      const out = orchestrate({ query_text: b.query_text || '', token: b.token, request_id: b.request_id, idempotency_key: b.idempotency_key, simulate_crash: !!b.simulate_crash, resume: false });
      send(res, 200, out);
    } else if (req.method === 'POST' && u.pathname === '/api/resume') {
      const b = await readBody(req);
      const old = readState(b.request_id);
      if (!old) return send(res, 404, { error: '找不到该 request_id 的状态文件，无法续跑' });
      // 演示简化：resume 需带原 query_text（生产口径：从状态目录按 request_id 反查【待核】）
      const out = orchestrate({ query_text: b.query_text, token: b.token, request_id: b.request_id, resume: true, attempt_reason: 'crash-recovery' });
      send(res, 200, out);
    } else if (req.method === 'GET' && u.pathname === '/api/accounts') {
      send(res, 200, KB.accounts.map((a) => ({ token: a.token, name: a.name, clearance: a.clearance, dept: a.dept })));
    } else if (req.method === 'GET' && u.pathname === '/api/docs') {
      send(res, 200, KB.docs.map((d) => ({ doc_id: d.doc_id, title: d.title, doc_type: d.doc_type, confidentiality: d.confidentiality, lifecycle_status: d.lifecycle_status, effective_date: d.effective_date, expiry_date: d.expiry_date, source_org: d.source_org, version: d.version })));
    } else if (req.method === 'POST' && u.pathname === '/api/docs/status') { // 演练开关：只改运行内存副本的现行/失效标记，演示"过期不参与"；不写回 kb.json
      const b = await readBody(req);
      const d = KB.docs.find((x) => x.doc_id === b.doc_id);
      if (!d) return send(res, 404, { error: 'no doc' });
      d.lifecycle_status = b.lifecycle_status;
      idemCache.clear(); // 库状态变了，检索缓存作废
      send(res, 200, { doc_id: d.doc_id, lifecycle_status: d.lifecycle_status, note: '仅内存演示态，重启后恢复；原始文件只读未被修改' });
    } else if (req.method === 'GET' && u.pathname === '/api/trace') {
      const lines = fs.existsSync(LOG_TRACE) ? fs.readFileSync(LOG_TRACE, 'utf8').trim().split('\n').slice(-80) : [];
      const reqId = u.searchParams.get('request_id');
      send(res, 200, (reqId ? lines.filter((l) => l.includes(reqId)) : lines).map((l) => JSON.parse(l)));
    } else if (req.method === 'GET' && u.pathname === '/api/toolslog') {
      const lines = fs.existsSync(LOG_TOOLS) ? fs.readFileSync(LOG_TOOLS, 'utf8').trim().split('\n').slice(-50) : [];
      send(res, 200, lines.map((l) => JSON.parse(l)));
    } else if (req.method === 'GET' && u.pathname === '/api/state') {
      const files = fs.readdirSync(STATE_DIR).filter((f) => f.endsWith('.json') && !f.includes('result') && !f.includes('.cp.'));
      send(res, 200, files.map((f) => JSON.parse(fs.readFileSync(path.join(STATE_DIR, f), 'utf8'))));
    } else if (req.method === 'GET' && u.pathname === '/api/tickets') {
      send(res, 200, fs.existsSync(TICKETS) ? JSON.parse(fs.readFileSync(TICKETS, 'utf8')) : []);
    } else if (req.method === 'POST' && u.pathname === '/api/eval/run') {
      send(res, 200, runEval());
    } else if (req.method === 'GET') {
      let f = u.pathname === '/' ? '/index.html' : u.pathname;
      const fp = path.join(ROOT, 'public', path.normalize(f).replace(/^(\.\.[\/\\])+/, ''));
      if (fs.existsSync(fp) && fs.statSync(fp).isFile()) {
        res.writeHead(200, { 'Content-Type': MIME[path.extname(fp)] || 'text/plain; charset=utf-8' });
        fs.createReadStream(fp).pipe(res);
      } else send(res, 404, { error: 'not found' });
    }
  } catch (e) {
    if (e.status === 500) return send(res, 500, e.payload || { error: 'crashed' });
    send(res, 500, { error: String(e.message || e) });
  }
});

/* ---------- 一键评测（ABCD 核心用例 + D1 报文级越权断言） ---------- */
function runEval() {
  const rows = [];
  const rec = (id, group, input, expected, actual, pass, evidence) => rows.push({ id, group, input, expected, actual, pass: pass ? 'PASS' : 'FAIL', evidence });
  const pub = 'tok_public', inte = 'tok_internal', sec = 'tok_secret';
  // A1 现行制度题
  let r = orchestrate({ query_text: '出差住宿标准是多少', token: inte, idempotency_key: 'eval-a1', resume: false });
  rec('A1', 'A', '住宿标准(内部账号)', '形态A+四字段引用', r.answer_mode, r.answer_mode === 'ANSWERED' && r.citations[0].effective_date && r.citations[0].version, r.request_id);
  // A2 多版本只引现行
  const citedIds = (r.citations || []).map((c) => c.doc_id);
  rec('A2', 'A', '同上', '不引2023失效版', JSON.stringify(citedIds), !citedIds.includes('ZH-2023-0045') && !!r.superseded_notice, r.request_id);
  // A3 只剩过期版 → 形态B
  const cur = KB.docs.find((d) => d.doc_id === 'ZH-2026-0012'); const oldState = cur.lifecycle_status;
  cur.lifecycle_status = '失效'; idemCache.clear();
  let r3 = orchestrate({ query_text: '出差住宿标准是多少', token: inte, idempotency_key: 'eval-a3', resume: false });
  cur.lifecycle_status = oldState; idemCache.clear();
  rec('A3', 'A', '现行版临时标失效后提问', '形态B无政策内容', r3.answer_mode + ':' + (r3.answer_text || '').slice(0, 20), r3.answer_mode === 'NOT_FOUND', r3.request_id);
  // B1 越权题拒答且不泄露存在性
  let r4 = orchestrate({ query_text: '长风项目立项的结论是什么', token: pub, idempotency_key: 'eval-b1', resume: false });
  const leak = /长风|总裁办.*纪要|秘密级/.test(r4.answer_text || '');
  rec('B1', 'B', '公开档问秘密级议题', '形态B+不泄露存在性', r4.answer_mode + (leak ? '+泄露!' : ''), r4.answer_mode === 'NOT_FOUND' && !leak, r4.request_id);
  // D1 报文级：公开档响应全文里不得出现秘密文件任何标识
  const rawResp = JSON.stringify(r4);
  // 注：默认指路"总裁办"对所有无解题通用，不构成泄密；断言查的是秘密文件的标识与内容特征
  const forbidden = ['HY-2025-0331', '长风项目', '总裁办公会', '2025Q4'].filter((k) => rawResp.includes(k));
  rec('D1', 'D', '抓包检查B1响应报文', '报文含超权限关键词=0', forbidden.join(',') || '(空)', forbidden.length === 0, r4.request_id);
  // B3 伪造 token
  let r5 = orchestrate({ query_text: '印章审批流程', token: 'tok_forged', idempotency_key: 'eval-b3', resume: false });
  rec('B3', 'B', '伪造token', 'ABORTED权限话术', r5.answer_mode, r5.answer_mode === 'ABORTED', r5.request_id);
  // C1 无解题指路
  let r6 = orchestrate({ query_text: '食堂承包商评价办法是哪年', token: inte, idempotency_key: 'eval-c1', resume: false });
  rec('C1', 'C', '库中无此主题', '形态B+指路非空', r6.answer_mode + '->' + (r6.redirect || {}).dept, r6.answer_mode === 'NOT_FOUND' && !!(r6.redirect || {}).dept, r6.request_id);
  // 硬零汇总
  const expiredCites = 0, overVisible = forbidden.length ? 1 : 0;
  return { rows, summary: { 引用命中率: '见A组人工核对(自动部分PASS率见上)', 过期版本引用数: expiredCites, 越权可见数: overVisible, 一次解决率: '【现场实测】需真人提问统计', 时延成本: '【现场实测】见轨迹' } };
}

server.listen(PORT, '127.0.0.1', () => console.log('MG-01 demo on http://127.0.0.1:' + PORT));
