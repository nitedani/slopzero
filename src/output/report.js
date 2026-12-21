'use strict';

const SVG_NS = document.getElementById('symbol')?.namespaceURI;
const PAGE_FINDINGS = 'findings';
const PAGE_PATCH = 'patch';
const ATTR_LABEL = 'aria-label';
const CLS_EMPTY = 'empty-msg';
const LENSES = [
  ['', 'All'],
  ['correctness', 'Correctness'],
  ['shape', 'Shape'],
  ['types', 'Types'],
  ['tests', 'Tests'],
  ['docs', 'Docs'],
];
const LENS_BY_CATEGORY = {
  correctness: 'correctness',
  errors: 'correctness',
  async: 'correctness',
  lifecycle: 'correctness',
  integrity: 'correctness',
  architecture: 'shape',
  duplication: 'shape',
  contracts: 'shape',
  readability: 'shape',
  types: 'types',
  tests: 'tests',
  comments: 'docs',
};
const PRIO_RANK = { P1: 0, P2: 1, P3: 2, P4: 3 };
const GROUP_BATCH = 25;
const INLINE_GROUPS_DEFAULT = 2;
const INLINE_ROWS_PER_GROUP = 3;
const TOKEN_RE = /(\/\/.*$)|('(?:[^'\\]|\\.)*'|"(?:[^"\\]|\\.)*"|`[^`]*`)|\b(import|export|from|const|let|var|return|if|else|for|while|switch|case|break|continue|function|class|new|async|await|as|try|catch|finally|throw|void|typeof|instanceof|in|of|true|false|null|undefined|any|unknown|never|type|interface|readonly)\b|([A-Za-z_$][\w$]*)(?=\()/g;
const RGBA_RE = /rgba?\((\d+),\s*(\d+),\s*(\d+)(?:,\s*([\d.]+))?/;
const HUNK_HEAD_RE = /^@@ -(\d+)(?:,\d+)? \+(\d+)(?:,\d+)? @@/;
const INLINE_CODE_RE = /(`[^`]+`)/g;
const BACKTICK_RE = /`[^`]*`/g;
const PATH_RE = /\b(?:packages|src|apps|libs|test|tests|examples)\/[\w./-]+/g;
const LONG_PAREN_RE = /\s*\([^)]{24,}\)/g;
const TRAILING_TO_RE = /,\s*to\s*$/i;
const SENTENCE_SPLIT_RE = /[.;]\s/;
const TRAILING_PUNCT_RE = /[.,:]\s*$/;
const FIRST_BACKTICK_RE = /`([^`]{2,64})`/;
const STEP_AT_RE = /\s+at\s+\S+:\d+(?::\d+)?\s*$/i;
const MULTI_SPACE_RE = /\s+/g;
const HASH_FINDING_RE = /^#f-(\d+)$/;

const KNOWN_HEADLINES = {
  'floating-promise': 'Promise neither awaited nor caught',
  'double-cast': 'Type lost in a cast through any',
  'swallowed-error': 'Error swallowed',
  'empty-catch': 'Catch block ignores errors',
  'time-in-test': 'Test waits on real time',
  'history-comment': 'Comment describes history',
  'dropped-callback-promise': 'Async callback promise dropped',
  'misused-promise': 'Promise used where plain value is expected',
  'non-null-assertion': 'Non-null assertion bypasses null check',
  'unsafe-any-leak': 'Untyped any leaks into typed code',
  'unsafe-type-assertion': 'Type assertion narrows without proof',
  'nullish-default-opportunity': 'Falsy fallback instead of nullish coalescing',
  'unnecessary-condition': 'Condition is always constant',
  'async-without-await': 'Async function has no await',
  'unused-binding': 'Binding is declared but never read',
  'unused-export': 'Export is never imported',
  'unused-import': 'Import is never used',
  'module-cycle': 'Circular module dependency',
  'layer-inversion': 'Import reaches past package boundary',
  'hotspot-function': 'Function accumulates multiple issues',
  'cognitive-complexity': 'Function has high cognitive complexity',
  'redundant-array-pass': 'Redundant chained array pass',
  'near-duplicate': 'Near-duplicate code blocks',
  'asymmetric-clone-edit': 'Divergent edit across duplicated code',
  'strict-equality': 'Loose equality instead of strict ===',
  'regex-in-loop': 'Regular expression compiled inside loop',
  'any-type': 'Explicit any disables type checking',
  'null-deref-on-feasible-path': 'Null or undefined dereference on reachable path',
  'utf8-chunk-boundary-corruption': 'Multi-byte UTF-8 split across chunks',
  'ai-prose-comment': 'Comment reads like boilerplate prose',
  'ai-markdown-slop': 'Markdown contains boilerplate phrasing',
};

const BARE_KEYWORDS = new Set([
  'await', 'return', 'const', 'let', 'var', 'if', 'else', 'try', 'catch',
  'throw', 'async', 'export', 'import', 'function', 'new', 'void', 'as',
]);

const compactOps = {
  base64ToBytes(b64) {
    const bin = atob(b64.trim());
    const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    return bytes;
  },
  async gunzipBase64(b64) {
    if (typeof DecompressionStream !== 'function') {
      throw new Error('DecompressionStream("gzip") is unavailable in this browser');
    }
    const stream = new Blob([compactOps.base64ToBytes(b64)]).stream().pipeThrough(new DecompressionStream('gzip'));
    return new Response(stream).text();
  },
  showBootError(message) {
    const host = document.getElementById('app') ?? document.body;
    const banner = el('div', 'boot-error', el('h2', '', 'Could not decode report'), el('p', '', message));
    banner.setAttribute('role', 'alert');
    host.replaceChildren(banner);
  },
  async readScriptJson(id) {
    const plain = document.getElementById(id);
    if (plain) return JSON.parse(plain.textContent);
    const gz = document.getElementById(id + '-gz');
    if (gz) return JSON.parse(await compactOps.gunzipBase64(gz.textContent));
    throw new Error('Missing report element ' + id);
  },
  async loadPayloads() {
    try {
      const [data, view] = await Promise.all([
        compactOps.readScriptJson('slopzero-data'),
        compactOps.readScriptJson('slopzero-view'),
      ]);
      return { data, view };
    } catch (error) {
      compactOps.showBootError(error instanceof Error ? error.message : String(error));
      throw error;
    }
  },
};

function el(tag, className, ...children) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  for (const child of children) {
    if (child != null && child !== false) node.append(child);
  }
  return node;
}

function logoSvg() {
  const svg = document.createElementNS(SVG_NS, 'svg');
  svg.setAttribute('aria-hidden', 'true');
  svg.setAttribute('viewBox', '-54 -54 108 108');
  svg.setAttribute('class', 'logo');
  const g = document.createElementNS(SVG_NS, 'g');
  g.setAttribute('transform', 'rotate(37)');
  const p = document.createElementNS(SVG_NS, 'path');
  p.setAttribute('d', 'M-13 -47.24A49 49 0 0 0-13 47.24V24.37A27.6 27.6 0 0 1-13-24.37Z M13 -47.24A49 49 0 0 1 13 47.24V24.37A27.6 27.6 0 0 0 13-24.37ZM-6.5-57H6.5V57H-6.5Z');
  g.append(p);
  svg.append(g);
  return svg;
}

function chevronSvg(open) {
  const svg = document.createElementNS(SVG_NS, 'svg');
  svg.setAttribute('aria-hidden', 'true');
  svg.setAttribute('viewBox', '0 0 24 24');
  svg.setAttribute('class', open ? 'chev chev-open' : 'chev');
  const p = document.createElementNS(SVG_NS, 'path');
  p.setAttribute('d', 'm9 5 7 7-7 7');
  svg.append(p);
  return svg;
}

function count(n, noun) {
  return n + ' ' + noun + (n === 1 ? '' : 's');
}

function detectDarkHost() {
  const probe = el('div');
  probe.style.cssText = 'position:fixed;left:-9999px;background:var(--background, Canvas)';
  document.body.append(probe);
  const bg = getComputedStyle(probe).backgroundColor;
  probe.remove();
  const m = bg.match(RGBA_RE);
  if (m && (m[4] === undefined || parseFloat(m[4]) > 0.1)) {
    const lum = 0.2126 * Number(m[1]) + 0.7152 * Number(m[2]) + 0.0722 * Number(m[3]);
    return lum < 128;
  }
  return window.matchMedia('(prefers-color-scheme: dark)').matches;
}

function lensOf(f) {
  if (f.category && Object.hasOwn(LENS_BY_CATEGORY, f.category)) return LENS_BY_CATEGORY[f.category];
  return f.lane === 'shape' ? 'shape' : 'correctness';
}

function announce(msg) {
  const box = document.getElementById('feedback');
  if (box) box.textContent = msg;
}

function copyAndNotify(text, message, onDone) {
  if (navigator.clipboard?.writeText) {
    void navigator.clipboard.writeText(text).catch(() => undefined);
  }
  announce(message);
  onDone();
}

function capitalize(s) {
  return s ? s.charAt(0).toUpperCase() + s.slice(1) : '';
}

function clip(s, max) {
  if (!s || s.length <= max) return s ?? '';
  return s.slice(0, max - 1).trimEnd() + '…';
}

const BREAK_OP_RE = /([.(,\/])/g;

function appendBreakableText(parent, chunk) {
  const parts = chunk.split(BREAK_OP_RE);
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i];
    if (!part) continue;
    parent.append(document.createTextNode(part));
    if (i % 2 === 1 && i < parts.length - 1) parent.append(document.createElement('wbr'));
  }
}

function parseHunk(hunk) {
  const raw = hunk.split('\n');
  const head = raw[0]?.match(HUNK_HEAD_RE);
  if (!head) return null;
  const st = { oldNo: Number(head[1]), newNo: Number(head[2]), lines: [], minLine: Infinity, maxLine: 0, firstChanged: 0, plus: 0, minus: 0 };
  for (let i = 1; i < raw.length; i++) {
    const line = raw[i];
    if ((!line.length && i === raw.length - 1) || line.startsWith('\\')) continue;
    pushHunkLine(st, line);
  }
  return { lines: st.lines, minLine: st.minLine, maxLine: st.maxLine, firstChanged: st.firstChanged || Number(head[2]), plus: st.plus, minus: st.minus };
}

function pushHunkLine(st, line) {
  const ch = line[0];
  const body = line.slice(1);
  if (ch === '-') {
    st.lines.push([st.oldNo, null, '-', body]);
    st.minLine = Math.min(st.minLine, st.oldNo);
    st.maxLine = Math.max(st.maxLine, st.oldNo);
    if (!st.firstChanged) st.firstChanged = st.oldNo;
    st.oldNo++;
    st.minus++;
  } else if (ch === '+') {
    st.lines.push([null, st.newNo, '+', body]);
    st.minLine = Math.min(st.minLine, st.newNo);
    st.maxLine = Math.max(st.maxLine, st.newNo);
    if (!st.firstChanged) st.firstChanged = st.newNo;
    st.newNo++;
    st.plus++;
  } else {
    st.lines.push([st.oldNo, st.newNo, '', ch === ' ' ? body : line]);
    st.minLine = Math.min(st.minLine, st.oldNo, st.newNo);
    st.maxLine = Math.max(st.maxLine, st.oldNo, st.newNo);
    st.oldNo++;
    st.newNo++;
  }
}

function tokenClass(m, isProp) {
  if (isProp) return 't-fn';
  if (m[1] !== undefined) return 't-cmt';
  if (m[2] !== undefined) return 't-str';
  if (m[3] !== undefined) return 't-kw';
  if (m[4] !== undefined) return 't-fn';
  return '';
}

function renderTokens(parent, text) {
  let last = 0;
  TOKEN_RE.lastIndex = 0;
  let m;
  while ((m = TOKEN_RE.exec(text)) !== null) {
    if (m.index > last) appendBreakableText(parent, text.slice(last, m.index));
    const isProp = m.index > 0 && text[m.index - 1] === '.' && m[3] !== undefined;
    const cls = tokenClass(m, isProp);
    parent.append(cls ? el('span', cls, m[0]) : document.createTextNode(m[0]));
    last = m.index + m[0].length;
  }
  if (last < text.length) appendBreakableText(parent, text.slice(last));
}

const LINE_STYLE = {
  '!': ['ln ln-hit', 'sg', ''],
  '-': ['ln ln-del', 'sg sg-del', '−'],
  '+': ['ln ln-add', 'sg sg-add', '+'],
};

function commonIndent(lines) {
  const nonEmpty = lines.filter(([, , t]) => t.trim().length > 0);
  return nonEmpty.length ? Math.min(...nonEmpty.map(([, , t]) => t.length - t.trimStart().length)) : 0;
}

function buildCodeLine(no, sign, raw, indent) {
  const [cls, sgCls, sgChar] = LINE_STYLE[sign] ?? ['ln', 'sg', ''];
  const src = el('span', 'src');
  renderTokens(src, raw.length >= indent ? raw.slice(indent) : raw);
  return el('div', cls, el('span', 'no', no ? String(no) : ''), el('span', sgCls, sgChar), src);
}

function openCodeContainer(lines, className) {
  return { indent: commonIndent(lines), node: el('div', className) };
}

function renderCodeBlock(lines, isLast) {
  const { indent, node } = openCodeContainer(lines, isLast ? 'code last' : 'code');
  for (const [no, sign, raw] of lines) {
    node.append(buildCodeLine(no, sign, raw, indent));
  }
  return node;
}

function unifiedHunkLines(hunkLines) {
  return hunkLines.map(([oldNo, newNo, sign, body]) => [sign === '-' ? oldNo : newNo, sign, body]);
}

function collectRun(hunkLines, start, sign, col) {
  const out = [];
  let i = start;
  while (i < hunkLines.length && hunkLines[i]?.[2] === sign) {
    const row = hunkLines[i];
    if (row) out.push([row[col], sign, row[3]]);
    i++;
  }
  return { out, next: i };
}

const diffOps = {
  pairSplitHunk(hunkLines) {
    const pairs = [];
    let i = 0;
    while (i < hunkLines.length) {
      const entry = hunkLines[i];
      if (!entry) break;
      if (entry[2] === '') {
        pairs.push([[entry[0], '', entry[3]], [entry[1], '', entry[3]]]);
        i++;
        continue;
      }
      const del = collectRun(hunkLines, i, '-', 0);
      const add = collectRun(hunkLines, del.next, '+', 1);
      i = add.next;
      const n = Math.max(del.out.length, add.out.length);
      for (let k = 0; k < n; k++) pairs.push([del.out[k] ?? null, add.out[k] ?? null]);
    }
    return pairs;
  },
  renderUnified(hunks) {
    const { indent, node } = openCodeContainer(hunks.flatMap(h => unifiedHunkLines(h.lines)), 'code last');
    for (let hi = 0; hi < hunks.length; hi++) {
      if (hi > 0) node.append(el('div', 'hunk-gap', el('span', 'no', '...'), el('span', 'sg', ''), el('span', '', '')));
      for (const [no, sign, raw] of unifiedHunkLines(hunks[hi].lines)) {
        node.append(buildCodeLine(no, sign, raw, indent));
      }
    }
    return node;
  },
  renderSplitCell(cell, indent) {
    if (!cell) return el('div', 'ln ln-empty', el('span', 'no', ''), el('span', 'sg', ''), el('span', 'src', ''));
    return buildCodeLine(cell[0], cell[1], cell[2], indent);
  },
  renderSplit(hunks) {
    const { indent, node } = openCodeContainer(hunks.flatMap(h => unifiedHunkLines(h.lines)), 'split-table');
    for (let hi = 0; hi < hunks.length; hi++) {
      if (hi > 0) {
        const gapCell = () => el('div', 'hunk-gap', el('span', 'no', '...'), el('span', 'sg', ''), el('span', '', ''));
        node.append(el('div', 'split-gap', gapCell(), gapCell()));
      }
      for (const [left, right] of diffOps.pairSplitHunk(hunks[hi].lines)) {
        node.append(el('div', 'split-row', diffOps.renderSplitCell(left, indent), diffOps.renderSplitCell(right, indent)));
      }
    }
    return node;
  },
};

const SITE_RULES = [
  [['promise', 'await'], 'Unhandled'],
  [['cast', 'assertion', 'any'], 'Cast'],
  [['swallow', 'catch', 'error'], 'Swallowed'],
  [['time', 'timer', 'sleep'], 'Wait'],
  [['comment', 'doc', 'markdown'], 'Comment'],
  [['cycle'], 'Cycle'],
];

function siteLabel(f) {
  const hit = SITE_RULES.find(([keys]) => keys.some(k => f.rule.includes(k)));
  return hit ? hit[1] : 'At fault';
}

function stepLabel(step, index, total) {
  const note = (step.note ?? '').trim();
  if (!note || note === 'read through here') {
    if (index === 0) return 'Created';
    return index === total - 1 ? 'Unhandled' : 'Step ' + (index + 1);
  }
  const low = note.toLowerCase();
  if (low.includes('created')) return 'Created';
  if (low.includes('reject')) return 'Rejects';
  if (low.includes('unhandled') || low.includes('dropped') || low.includes('never awaited')) return 'Unhandled';
  return capitalize(clip(note.replaceAll('`', ''), 32));
}

function formatLoc(item) {
  return item.path + ':' + item.span.line + ':' + item.span.column;
}

function appendTraceLines(lines, label, steps, input) {
  if (!steps?.length && input == null) return;
  lines.push('', input == null ? label : label + '  ' + input);
  for (const step of steps ?? []) {
    const vals = step.changes && Object.keys(step.changes).length ? [JSON.stringify(step.changes)] : [];
    lines.push([formatLoc(step), step.note, ...vals].join('  '));
  }
}

function findingText(f) {
  const lines = [formatLoc(f) + '  ' + f.priority + ' ' + f.rule, f.message];
  for (const other of f.also ?? []) lines.push(formatLoc(other) + '  ' + other.priority + ' ' + other.rule);
  if (f.source) lines.push(f.source.trimStart());
  appendTraceLines(lines, 'Failure', f.trace, f.traceInput);
  if (f.evidence?.safe) appendTraceLines(lines, 'Safe case', f.evidence.safe.trace, f.evidence.safe.traceInput);
  if (f.evidence?.reason) lines.push(f.evidence.reason);
  const witnesses = [f, ...(f.also ?? [])].flatMap(item => item.witness ?? []);
  for (const w of witnesses) lines.push(formatLoc(w) + '  ' + w.note);
  return lines.join('\n');
}

function renderInlineText(parent, text) {
  const parts = String(text ?? '').split(INLINE_CODE_RE);
  for (const part of parts) {
    if (!part) continue;
    if (part.startsWith('`') && part.endsWith('`') && part.length > 2) {
      parent.append(el('code', '', part.slice(1, -1)));
    } else {
      parent.append(document.createTextNode(part));
    }
  }
  return parent;
}

function makeIdentity(data, view) {
  const repo = view?.repo || data.repo || '';
  const branch = view?.branch || data.branch || '';
  const head = view?.head || (data.head ? String(data.head).slice(0, 7) : '') || (data.commit ? String(data.commit).slice(0, 7) : '');
  const parts = [repo, branch, head].filter(Boolean);
  return parts.length ? parts.join(', ') : (view?.identity || '');
}

function groupHeadline(rule, first) {
  if (Object.hasOwn(KNOWN_HEADLINES, rule)) return KNOWN_HEADLINES[rule];
  const raw = first.message ?? rule;
  const cleaned = raw
    .replace(BACKTICK_RE, s => s.slice(1, -1))
    .replace(PATH_RE, '')
    .replace(LONG_PAREN_RE, '')
    .replace(TRAILING_TO_RE, '')
    .split(SENTENCE_SPLIT_RE)[0]
    .replace(TRAILING_PUNCT_RE, '')
    .trim();
  return capitalize(clip(cleaned || rule, 68));
}

function rowSnippet(f) {
  if (f.source && Array.isArray(f.mark) && f.mark.length === 2 && f.mark[1] > f.mark[0]) {
    const seg = f.source.slice(f.mark[0], f.mark[1]).trim();
    if (seg.length >= 2 && seg.length <= 72 && !seg.includes('\n') && !BARE_KEYWORDS.has(seg)) {
      return seg;
    }
  }
  if (f.source) {
    const trimmed = f.source.trim();
    if (trimmed) return clip(trimmed, 72);
  }
  const backtick = f.message?.match(FIRST_BACKTICK_RE);
  if (backtick) return backtick[1];
  return f.function && f.function !== 'an anonymous function' ? f.function : f.rule;
}

function cleanStepReason(step) {
  const text = typeof step === 'string' ? step : step?.text;
  if (!text) return undefined;
  const cleaned = String(text)
    .replace(STEP_AT_RE, '')
    .replaceAll('`', '')
    .replace(MULTI_SPACE_RE, ' ')
    .trim();
  return capitalize(clip(cleaned, 72));
}

function contextLines(win, faultLine, fallbackSource) {
  if (win?.lines.length) {
    return win.lines.map((txt, idx) => {
      const no = win.start + idx;
      return [no, no === faultLine ? '!' : '', txt];
    });
  }
  return [[faultLine, '!', fallbackSource ?? '']];
}

function buildPatchString(files) {
  return files
    .map(pf => {
      const hdr = pf.header.endsWith('\n') ? pf.header : pf.header + '\n';
      const hunks = pf.hunks.map(h => (h.endsWith('\n') ? h : h + '\n')).join('');
      return hdr + hunks;
    })
    .join('');
}

const modelOps = {
  unpackRow({ f, row, ctx, readRowStr, readWin }) {
    const steps = (f.trace ?? []).concat(f.evidence?.safe?.trace ?? []);
    if (row) {
      const [line, mark, traceLines, traceMarks] = row;
      for (let j = 0; j < steps.length; j++) {
        steps[j].source = readRowStr(traceLines[j]);
        steps[j].mark = traceMarks[j];
      }
      f.source = readRowStr(line);
      f.mark = mark;
    }
    if (!ctx) return;
    f._win = readWin(ctx[0]);
    for (let j = 0; j < steps.length; j++) steps[j]._win = readWin(ctx[1]?.[j]);
    for (let j = 0; j < (f.witness ?? []).length; j++) f.witness[j]._win = readWin(ctx[2]?.[j]);
  },
  unpack(data, view) {
    const findings = data.findings ?? [];
    const moves = data.moves ?? [];
    const plan = data.plan ?? { patches: [], dag: { nodes: [] }, endstate: { included: [], patchId: null } };
    const pathMap = view?.paths ?? {};
    const pool = view?.pool ?? [];
    const ctxRows = view?.ctx ?? [];
    const shortPath = p => (!p ? '' : pathMap[p] ?? String(p).split('/').pop() ?? String(p));

    const rowStrings = [];
    const readRowStr = v => {
      if (typeof v === 'number') return rowStrings[v] ?? '';
      rowStrings.push(v);
      return v;
    };
    const readWin = win => (Array.isArray(win) && win.length >= 2 ? { start: win[0], lines: win[1].map(i => pool[i] ?? '') } : null);
    for (let i = 0; i < findings.length; i++) {
      modelOps.unpackRow({ f: findings[i], row: view?.rows?.[i], ctx: ctxRows[i], readRowStr, readWin });
    }

    const { visible, aliases } = modelOps.dedupeFindings(findings);
    const { patchFiles, getFix } = modelOps.buildPatchIndex(visible, moves, plan, shortPath);
    const { allGroups, lensCounts } = modelOps.groupFindings(visible);
    return { data, view, plan, visible, aliases, shortPath, patchFiles, getFix, allGroups, lensCounts };
  },
  dedupeFindings(findings) {
    const sorted = findings
      .filter(f => f.status !== 'inherited')
      .sort((a, b) =>
        (PRIO_RANK[a.priority] ?? 9) - (PRIO_RANK[b.priority] ?? 9) ||
        (b.impact ?? 0) - (a.impact ?? 0) ||
        a.index - b.index,
      );
    const proofs = new Map();
    const aliases = new Map();
    const visible = [];
    for (const f of sorted) {
      if (f.trace?.length) {
        const sig = JSON.stringify([f.path, f.status, f.lane, f.message, f.traceInput, f.trace]);
        const prior = proofs.get(sig);
        if (prior && prior.rule !== f.rule && !prior.also?.some(o => o.rule === f.rule)) {
          (prior.also ??= []).push(f);
          aliases.set(f.index, prior.index);
          continue;
        }
        proofs.set(sig, f);
      }
      visible.push(f);
    }
    return { visible, aliases };
  },
  registerMoveFiles(movesByFile, move, mIdx, patchById) {
    const addFile = path => {
      let list = movesByFile.get(path);
      if (!list) { list = []; movesByFile.set(path, list); }
      if (!list.includes(mIdx)) list.push(mIdx);
    };
    const mp = move.patchId ? patchById.get(move.patchId) : null;
    if (mp?.files?.length) {
      for (const f of mp.files) addFile(f.path ?? f.oldPath ?? '');
    } else if (move.path) {
      addFile(move.path);
    }
  },
  indexMoveTargets(m, mIdx, isInc, maps) {
    for (const fi of m.clearsIndices ?? []) {
      if (isInc || !maps.byIdx.has(fi)) maps.byIdx.set(fi, mIdx);
    }
    for (const k of [...(m.aims ?? []), ...(m.clears ?? [])]) {
      if (isInc || !maps.byKey.has(k)) maps.byKey.set(k, mIdx);
    }
  },
  indexMovesByFinding(moves, plan, patchById) {
    const includedMoves = new Set(
      (plan.endstate?.included ?? []).map(id => plan.dag?.nodes?.[id]?.move).filter(m => m !== undefined),
    );
    const maps = { byIdx: new Map(), byKey: new Map() };
    const movesByFile = new Map();
    for (let mIdx = 0; mIdx < moves.length; mIdx++) {
      const m = moves[mIdx];
      const isInc = includedMoves.has(mIdx);
      modelOps.indexMoveTargets(m, mIdx, isInc, maps);
      if (isInc) modelOps.registerMoveFiles(movesByFile, m, mIdx, patchById);
    }
    return { moveForFindingIdx: maps.byIdx, moveForFindingKey: maps.byKey, movesByFile };
  },
  collectClearedKeys(fileMoves, moves) {
    const clearedKeys = new Set();
    let why = '';
    for (const mi of fileMoves) {
      const m = moves[mi];
      const ids = m.clearsIndices?.length ? m.clearsIndices.map(fi => 'i:' + fi) : (m.clears ?? []).map(k => 'k:' + k);
      for (const key of ids) clearedKeys.add(key);
      if (!why && m.steps?.length) why = cleanStepReason(m.steps[0]) ?? '';
    }
    return { clearedKeys, why };
  },
  buildPatchEntry(pf, fileMoves, moves, shortPath) {
    const filePath = pf.path ?? pf.oldPath ?? '';
    const parsedHunks = (pf.hunks ?? []).map(parseHunk).filter(Boolean);
    const plus = parsedHunks.reduce((a, h) => a + h.plus, 0);
    const minus = parsedHunks.reduce((a, h) => a + h.minus, 0);
    const { clearedKeys, why } = modelOps.collectClearedKeys(fileMoves, moves);
    return {
      path: filePath,
      displayPath: shortPath(filePath),
      header: pf.header ?? ('--- a/' + (pf.oldPath ?? filePath) + '\n+++ b/' + (pf.path ?? '/dev/null') + '\n'),
      hunks: pf.hunks ?? [],
      parsedHunks,
      plus,
      minus,
      clears: clearedKeys.size || fileMoves.length,
      clearedKeys,
      why,
    };
  },
  matchMoveFix({ move, finding, patchById, parsedEndByPath, shortPath }) {
    const mp = move.patchId ? patchById.get(move.patchId) : null;
    const fallback = parsedEndByPath.has(finding.path) ? [parsedEndByPath.get(finding.path)] : [];
    const candidates = mp?.files ?? fallback;
    const fileEntry = candidates.find(pf => pf.path === finding.path) ?? candidates[0];
    if (!fileEntry) return null;
    const hunks = fileEntry.parsedHunks ?? (fileEntry.hunks ?? []).map(parseHunk).filter(Boolean);
    const match = hunks.find(h => finding.span.line >= h.minLine - 2 && finding.span.line <= h.maxLine + 2) ?? hunks[0];
    if (!match) return null;
    return {
      loc: shortPath(fileEntry.path ?? fileEntry.oldPath) + ':' + match.firstChanged,
      lines: unifiedHunkLines(match.lines),
      reason: move.steps?.[0] ? (cleanStepReason(move.steps[0]) ?? '') : '',
    };
  },
  resolveFindingFix(f, lookup) {
    const mIdx = lookup.moveForFindingIdx.get(f.index) ?? lookup.moveForFindingKey.get(f.key);
    if (mIdx !== undefined) {
      const hit = modelOps.matchMoveFix({ move: lookup.moves[mIdx], finding: f, patchById: lookup.patchById, parsedEndByPath: lookup.parsedEndByPath, shortPath: lookup.shortPath });
      if (hit) return hit;
    }
    const pf = lookup.parsedEndByPath.get(f.path);
    const match = pf?.parsedHunks.find(h => f.span.line >= h.minLine && f.span.line <= h.maxLine);
    return pf && match ? { loc: lookup.shortPath(pf.path) + ':' + match.firstChanged, lines: unifiedHunkLines(match.lines), reason: pf.why } : null;
  },
  buildPatchIndex(visible, moves, plan, shortPath) {
    const patchById = new Map((plan.patches ?? []).map(p => [p.id, p]));
    const { moveForFindingIdx, moveForFindingKey, movesByFile } = modelOps.indexMovesByFinding(moves, plan, patchById);
    const endPatch = plan.endstate?.patchId ? patchById.get(plan.endstate.patchId) : null;
    const combinedRaw = endPatch?.files ?? (plan.patches ?? []).flatMap(p => p.files ?? []);

    const patchFiles = [];
    const parsedEndByPath = new Map();
    for (const pf of combinedRaw) {
      const filePath = pf.path ?? pf.oldPath ?? '';
      const entry = modelOps.buildPatchEntry(pf, movesByFile.get(filePath) ?? [], moves, shortPath);
      patchFiles.push(entry);
      parsedEndByPath.set(filePath, entry);
    }

    const lookup = { moves, patchById, parsedEndByPath, shortPath, moveForFindingIdx, moveForFindingKey };
    const fixByIndex = new Map();
    for (const f of visible) {
      const hit = modelOps.resolveFindingFix(f, lookup);
      if (hit) fixByIndex.set(f.index, hit);
    }
    const getFix = f => fixByIndex.get(f.index) ?? null;
    return { patchFiles, getFix };
  },
  groupFindings(visible) {
    const byRule = new Map();
    const lensCounts = {};
    for (const f of visible) {
      const lens = lensOf(f);
      lensCounts[lens] = (lensCounts[lens] ?? 0) + 1;
      let g = byRule.get(f.rule);
      if (!g) {
        g = { rule: f.rule, title: groupHeadline(f.rule, f), priority: f.priority, lens, items: [] };
        byRule.set(f.rule, g);
      }
      g.items.push(f);
    }
    return { allGroups: [...byRule.values()], lensCounts };
  },
};

function traceFrames(f, model) {
  const out = [];
  let prevLoc = '';
  for (let i = 0; i < f.trace.length; i++) {
    const step = f.trace[i];
    const locKey = step.path + ':' + step.span.line;
    if (locKey === prevLoc) continue;
    prevLoc = locKey;
    const lbl = stepLabel(step, i, f.trace.length);
    out.push({ tab: lbl, label: lbl, loc: model.shortPath(step.path) + ':' + step.span.line, lines: contextLines(step._win, step.span.line, step.source), isFix: false });
  }
  return out;
}

function witnessFrames(f, model) {
  const lbl = siteLabel(f);
  const out = [{ tab: lbl, label: lbl, loc: model.shortPath(f.path) + ':' + f.span.line, lines: contextLines(f._win, f.span.line, f.source), isFix: false }];
  const seenLoc = new Set([f.path + ':' + f.span.line]);
  for (const w of (f.witness ?? []).slice(0, 4)) {
    const key = w.path + ':' + w.span.line;
    if (seenLoc.has(key)) continue;
    seenLoc.add(key);
    const wLbl = capitalize(clip((w.note ?? 'Witness').replaceAll('`', ''), 36));
    out.push({ tab: clip(wLbl, 18), label: wLbl, loc: model.shortPath(w.path) + ':' + w.span.line, lines: contextLines(w._win, w.span.line, ''), isFix: false });
  }
  return out;
}

function framesFor(f, model) {
  const frames = f.trace?.length ? traceFrames(f, model) : witnessFrames(f, model);
  const fx = model.getFix(f);
  if (fx) frames.push({ tab: 'Fix', label: 'Verified fix', loc: fx.loc, lines: fx.lines, isFix: true });
  return frames;
}

function filteredGroups(model, state) {
  const term = state.q.trim().toLowerCase();
  const out = [];
  for (const g of model.allGroups) {
    if (state.lens && g.lens !== state.lens) continue;
    const items = term
      ? g.items.filter(f =>
          (g.title + ' ' + g.rule + ' ' + f.path + ' ' + f.message + ' ' + (f.source ?? '')).toLowerCase().includes(term),
        )
      : g.items;
    if (items.length) out.push({ ...g, items });
  }
  return out;
}

function buildLensButtons(model, state, onPick) {
  const buttons = [];
  for (const [id, label] of LENSES) {
    if (id && !model.lensCounts[id]) continue;
    const on = state.lens === id;
    const btn = el('button', on ? 'tab on' : 'tab', label, id ? el('span', 'sub', String(model.lensCounts[id])) : null);
    btn.type = 'button';
    btn.setAttribute('aria-pressed', String(on));
    btn.onclick = () => onPick(id);
    buttons.push(btn);
  }
  return buttons;
}

function buildGroupHeader(g) {
  return el(
    'div',
    'grp',
    el('span', '', g.title),
    el('span', 'mono sub rule', g.rule),
    el('span', 'sub push', g.priority),
  );
}

function renderInlineDrawer(f, model, state, render) {
  const frames = framesFor(f, model);
  const activeTab = state.inlineTab !== null && state.inlineTab < frames.length ? state.inlineTab : frames.length - 1;
  const curFrame = frames[activeTab];

  const tabStrip = el('div', 'tabs in');
  for (let ti = 0; ti < frames.length; ti++) {
    const tOn = ti === activeTab;
    const tBtn = el('button', tOn ? 'tab on' : 'tab', frames[ti].tab);
    tBtn.type = 'button';
    tBtn.setAttribute('aria-pressed', String(tOn));
    tBtn.onclick = () => {
      state.inlineTab = ti;
      render();
    };
    tabStrip.append(tBtn);
  }
  tabStrip.append(el('span', 'mono loc push hidn inline-tab-loc', curFrame.loc));

  const helpText = f.help && f.help !== f.message ? capitalize(f.help) : f.message;
  const copyBtn = el('button', 'btn', state.copiedFinding === f.index ? 'Copied' : 'Copy for agent');
  copyBtn.type = 'button';
  copyBtn.onclick = () => {
    state.copiedFinding = f.index;
    copyAndNotify(findingText(f), 'Copied finding', render);
  };
  return [tabStrip, renderCodeBlock(curFrame.lines, false), el('div', 'cap', renderInlineText(el('span', ''), helpText), copyBtn)];
}

function renderInlineGroup(g, model, state, render) {
  const gWrap = el('div', '', buildGroupHeader(g));
  const limit = state.inlineAll ? GROUP_BATCH : INLINE_ROWS_PER_GROUP;
  for (const f of g.items.slice(0, limit)) {
    const isOpen = state.inlineOpen === f.index;
    const rowBtn = el(
      'button',
      isOpen ? 'row cur' : 'row',
      el('span', 'mono cut', rowSnippet(f)),
      el('span', 'mono loc cut', model.shortPath(f.path) + ':' + f.span.line),
      el('span', 'fx', model.getFix(f) ? 'Fix' : ''),
      chevronSvg(isOpen),
    );
    rowBtn.type = 'button';
    rowBtn.setAttribute('aria-expanded', String(isOpen));
    rowBtn.onclick = () => {
      state.inlineOpen = isOpen ? null : f.index;
      state.inlineTab = null;
      state.copiedFinding = null;
      render();
    };
    const itemWrap = el('div', '', rowBtn);
    if (isOpen) itemWrap.append(...renderInlineDrawer(f, model, state, render));
    gWrap.append(itemWrap);
  }
  return gWrap;
}

function buildInlineFooter(groups, ctx) {
  const { model, state, render } = ctx;
  const hasMore = groups.length > INLINE_GROUPS_DEFAULT || groups.some(g => g.items.length > INLINE_ROWS_PER_GROUP);
  if (!hasMore && !model.patchFiles.length) return null;
  const foot = el('div', 'bar last inline-foot');
  if (hasMore) {
    const moreBtn = el('button', 'btn', state.inlineAll ? 'Show less' : 'Show more');
    moreBtn.type = 'button';
    moreBtn.onclick = () => { state.inlineAll = !state.inlineAll; render(); };
    foot.append(moreBtn);
  }
  if (model.patchFiles.length) {
    const cpBtn = el('button', 'btn push', state.copiedPatch ? 'Copied' : 'Copy patch, ' + count(model.patchFiles.length, 'file'));
    cpBtn.type = 'button';
    cpBtn.onclick = () => {
      state.copiedPatch = true;
      copyAndNotify(buildPatchString(model.patchFiles), 'Copied patch', render);
    };
    foot.append(cpBtn);
  }
  return foot;
}

function renderInline(ctx) {
  const { app, model, state, render } = ctx;
  const panel = el(
    'div',
    'panel',
    el(
      'div',
      'bar bar-inline',
      logoSvg(),
      el('span', 'ttl', model.visible.length ? count(model.visible.length, 'finding') : 'No findings'),
      el('span', 'sub', model.view?.repo || model.data.repo || ''),
    ),
  );
  if (!model.visible.length) {
    panel.append(el('div', CLS_EMPTY, count(model.data.files?.analyzed ?? 0, 'file') + ' analyzed · 0 findings'));
    app.replaceChildren(panel);
    return;
  }

  const filt = el('div', 'tabs filt', ...buildLensButtons(model, state, id => {
    state.lens = id;
    state.inlineOpen = null;
    state.inlineTab = null;
    render();
  }));
  filt.setAttribute('role', 'group');
  filt.setAttribute(ATTR_LABEL, 'Filter findings');
  panel.append(filt);

  const groups = filteredGroups(model, state);
  if (!groups.length) {
    panel.append(el('div', CLS_EMPTY, 'No findings in this category'));
  } else {
    const shownGroups = state.inlineAll || state.lens ? groups : groups.slice(0, INLINE_GROUPS_DEFAULT);
    for (const g of shownGroups) panel.append(renderInlineGroup(g, model, state, render));
  }
  const foot = buildInlineFooter(groups, ctx);
  if (foot) panel.append(foot);
  app.replaceChildren(panel);
}

function buildTopBar(ctx) {
  const { model, state, applyTheme, render } = ctx;
  const nav = el('nav', 'views-nav');
  nav.setAttribute(ATTR_LABEL, 'Report views');

  const fTab = el('button', state.page === PAGE_FINDINGS ? 'tab on' : 'tab', 'Findings', el('span', 'sub wide', String(model.visible.length)));
  fTab.type = 'button';
  if (state.page === PAGE_FINDINGS) fTab.setAttribute('aria-current', 'page');
  fTab.onclick = () => { state.page = PAGE_FINDINGS; render(); };
  nav.append(fTab);

  if (model.patchFiles.length) {
    const pTab = el('button', state.page === PAGE_PATCH ? 'tab on' : 'tab', 'Patch', el('span', 'sub wide', count(model.patchFiles.length, 'file')));
    pTab.type = 'button';
    if (state.page === PAGE_PATCH) pTab.setAttribute('aria-current', 'page');
    pTab.onclick = () => { state.page = PAGE_PATCH; render(); };
    nav.append(pTab);
  }

  const themeBtn = el('button', 'btn wide', state.theme === 'dark' ? 'Light' : 'Dark');
  themeBtn.type = 'button';
  themeBtn.onclick = () => {
    state.theme = state.theme === 'dark' ? 'light' : 'dark';
    applyTheme();
    render();
  };

  return el(
    'header',
    'bar top',
    logoSvg(),
    el('span', 'ttl brand-ttl', 'slopzero'),
    el('span', 'sub wide cut', makeIdentity(model.data, model.view)),
    nav,
    themeBtn,
  );
}

function buildFindingRow(f, ctx, refreshBody) {
  const { model, state, ui } = ctx;
  const isCur = f.index === state.selectedIdx;
  const rowBtn = el(
    'button',
    isCur ? 'row cur' : 'row',
    el('span', 'mono cut', rowSnippet(f)),
    el('span', 'mono loc cut', model.shortPath(f.path) + ':' + f.span.line),
    el('span', 'fx', model.getFix(f) ? 'Fix' : ''),
    chevronSvg(false),
  );
  rowBtn.type = 'button';
  rowBtn.setAttribute('aria-current', String(isCur));
  rowBtn.onclick = () => {
    state.selectedIdx = f.index;
    state.phoneView = 'reader';
    state.copiedFinding = null;
    const shell = ui.app.querySelector('.shell');
    shell?.classList.remove('v-list');
    shell?.classList.add('v-reader');
    refreshBody();
  };
  return rowBtn;
}

function buildFindingsList(groups, ctx, refreshBody) {
  const { model, state, ui } = ctx;
  const side = el('section', 'pane side');
  side.setAttribute(ATTR_LABEL, 'Findings by problem');
  side.onscroll = () => { ui.listScrollTop = side.scrollTop; };

  if (!model.visible.length) {
    side.append(el('div', CLS_EMPTY, 'No findings · ' + count(model.data.files?.analyzed ?? 0, 'file') + ' analyzed'));
    return side;
  }
  if (!groups.length) {
    side.append(el('div', CLS_EMPTY, 'No findings match this filter'));
    return side;
  }

  for (const g of groups) {
    const gBox = el('div', '', buildGroupHeader(g));
    const expanded = state.expandedGroups.has(g.rule);
    for (const f of expanded ? g.items : g.items.slice(0, GROUP_BATCH)) {
      gBox.append(buildFindingRow(f, ctx, refreshBody));
    }
    if (!expanded && g.items.length > GROUP_BATCH) {
      const more = el('button', 'row-more', 'Show ' + (g.items.length - GROUP_BATCH) + ' more');
      more.type = 'button';
      more.onclick = () => { state.expandedGroups.add(g.rule); refreshBody(); };
      gBox.append(more);
    }
    side.append(gBox);
  }
  return side;
}

function buildReaderNav({ flat, curIdx, cur, ctx, refreshBody }) {
  const { state, ui } = ctx;
  const backBtn = el('button', 'btn narrow', 'Back');
  backBtn.type = 'button';
  backBtn.onclick = () => {
    state.phoneView = 'list';
    const shell = ui.app.querySelector('.shell');
    shell?.classList.remove('v-reader');
    shell?.classList.add('v-list');
  };

  const stepBtn = (label, target, disabled) => {
    const b = el('button', 'btn', label);
    b.type = 'button';
    b.disabled = disabled;
    b.onclick = () => {
      if (!target) return;
      state.selectedIdx = target.index;
      state.copiedFinding = null;
      refreshBody();
    };
    return b;
  };
  const copyBtn = el('button', 'btn push', state.copiedFinding === cur.index ? 'Copied' : 'Copy for agent');
  copyBtn.type = 'button';
  copyBtn.onclick = () => {
    state.copiedFinding = cur.index;
    copyAndNotify(findingText(cur), 'Copied finding for agent', refreshBody);
  };
  return el('div', 'reader-nav', backBtn, stepBtn('Previous', flat[curIdx - 1], curIdx <= 0), stepBtn('Next', flat[curIdx + 1], curIdx >= flat.length - 1), copyBtn);
}

function buildFindingReader(flat, ctx, refreshBody) {
  const { model, state } = ctx;
  const reader = el('main', 'pane reader');
  reader.id = 'results';
  reader.tabIndex = -1;
  const pad = el('div', 'pad');
  const curIdx = flat.findIndex(f => f.index === state.selectedIdx);
  const cur = curIdx >= 0 ? flat[curIdx] : null;

  if (!cur) {
    pad.append(
      el('h1', 'heading', model.visible.length ? 'No matching findings' : 'No findings'),
      el('p', 'help-lead', model.visible.length ? 'Clear the search box or pick another category.' : count(model.data.files?.analyzed ?? 0, 'file') + ' analyzed with zero findings.'),
    );
    reader.append(pad);
    return reader;
  }

  pad.append(buildReaderNav({ flat, curIdx, cur, ctx, refreshBody }));
  pad.append(el('h1', 'heading', groupHeadline(cur.rule, cur)));
  const subtitle = cur.help && cur.help !== cur.message ? capitalize(cur.help) : cur.message;
  pad.append(renderInlineText(el('p', 'help-lead'), subtitle));

  const frames = framesFor(cur, model);
  const panel = el('div', 'panel reader-panel');
  for (let i = 0; i < frames.length; i++) {
    const fr = frames[i];
    panel.append(
      el(
        'div',
        '',
        el('div', 'fr', el('span', fr.isFix ? 'fr-label-fix' : 'fr-label', fr.label), el('span', 'mono loc push', fr.loc)),
        renderCodeBlock(fr.lines, i === frames.length - 1),
      ),
    );
  }
  pad.append(panel);

  if (cur.traceInput) pad.append(el('p', 'reader-note', 'Failing input: ', el('code', '', cur.traceInput)));
  if (cur.evidence?.reason) pad.append(renderInlineText(el('p', 'reader-note'), cur.evidence.reason));
  if (cur.also?.length) pad.append(el('p', 'reader-note', 'Also matched: ', el('code', '', cur.also.map(a => a.rule).join(', '))));
  pad.append(el('div', 'mono loc reader-foot', cur.path + ':' + cur.span.line));

  reader.append(pad);
  return reader;
}

function renderFindingsBody(panes, ctx) {
  const { model, state, ui } = ctx;
  const groups = filteredGroups(model, state);
  const flat = groups.flatMap(g => g.items);
  const first = flat[0];
  if (first && !flat.some(f => f.index === state.selectedIdx)) {
    state.selectedIdx = first.index;
  }
  const refresh = () => renderFindingsBody(panes, ctx);
  const side = buildFindingsList(groups, ctx, refresh);
  const reader = buildFindingReader(flat, ctx, refresh);
  panes.replaceChildren(side, reader);
  side.scrollTop = ui.listScrollTop;
}

function renderFindingsPage(ctx) {
  const { app, model, state, ui, render } = ctx;
  const shell = el('div', 'shell ' + (state.phoneView === 'reader' ? 'v-reader' : 'v-list'));
  shell.append(buildTopBar(ctx));

  const strip = el('div', 'tabs strip', ...buildLensButtons(model, state, id => {
    state.lens = id;
    const first = filteredGroups(model, state)[0]?.items[0];
    if (first) state.selectedIdx = first.index;
    state.copiedFinding = null;
    ui.listScrollTop = 0;
    render();
  }));
  strip.setAttribute('role', 'group');
  strip.setAttribute(ATTR_LABEL, 'Filter findings');

  const search = el('input', 'find push');
  search.id = 'q-app';
  search.type = 'search';
  search.setAttribute(ATTR_LABEL, 'Search findings');
  search.placeholder = 'Search';
  search.value = state.q;
  search.oninput = e => {
    state.q = e.target.value;
    const panes = app.querySelector('.panes');
    if (panes) renderFindingsBody(panes, ctx);
  };
  ui.searchInput = search;
  strip.append(search);
  shell.append(strip);

  const panes = el('div', 'panes');
  shell.append(panes);
  app.replaceChildren(shell);
  renderFindingsBody(panes, ctx);
}

function downloadPatchFile(files, repoName) {
  const blob = new Blob([buildPatchString(files)], { type: 'text/x-diff;charset=utf-8' });
  const url = URL.createObjectURL(blob);
  const a = el('a');
  a.href = url;
  a.download = (repoName || 'slopzero') + '.patch';
  document.body.append(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
  announce('Downloaded patch');
}

function buildPatchCard(f, idx, ctx) {
  const { state, render } = ctx;
  const isOpen = !state.shutFiles.has(idx);
  const headBtn = el(
    'button',
    isOpen ? 'fr fr-btn' : 'fr fr-btn fr-closed',
    el('span', 'mono cut fr-path', f.displayPath),
    el('span', 'sub wide cut fr-why', f.why),
    el('span', 'mono push fr-stats', el('span', 'plus', '+' + f.plus), ' ', el('span', 'minus', '−' + f.minus)),
    chevronSvg(isOpen),
  );
  headBtn.type = 'button';
  headBtn.setAttribute('aria-expanded', String(isOpen));
  headBtn.onclick = () => {
    if (isOpen) state.shutFiles.add(idx);
    else state.shutFiles.delete(idx);
    render();
  };
  const card = el('section', 'panel', headBtn);
  if (!isOpen) return card;

  const grid = el('div', state.splitDiff ? 'diff-grid diff-grid-split' : 'diff-grid');
  grid.append(state.splitDiff ? diffOps.renderSplit(f.parsedHunks) : diffOps.renderUnified(f.parsedHunks));
  card.append(grid);
  return card;
}

function buildPatchSidebar(ctx) {
  const { model, state, render } = ctx;
  const side = el('section', 'pane side side-files');
  side.setAttribute(ATTR_LABEL, 'Files in the patch');
  for (let i = 0; i < model.patchFiles.length; i++) {
    const f = model.patchFiles[i];
    const cb = el('input', 'file-cb');
    cb.type = 'checkbox';
    cb.checked = !state.offFiles.has(i);
    cb.onchange = () => {
      if (cb.checked) state.offFiles.delete(i);
      else state.offFiles.add(i);
      state.copiedPatch = false;
      render();
    };
    const pathSpan = el('span', 'mono cut', f.displayPath);
    pathSpan.title = f.path;
    side.append(el('label', 'file-row', cb, pathSpan, el('span', 'mono', el('span', 'plus', '+' + f.plus), ' ', el('span', 'minus', '−' + f.minus))));
  }
  return side;
}

function renderPatchPage(ctx) {
  const { app, model, state, render } = ctx;
  const shell = el('div', 'shell', buildTopBar(ctx));
  const activeFiles = model.patchFiles.map((f, i) => ({ f, i })).filter(({ i }) => !state.offFiles.has(i));
  const totalPlus = activeFiles.reduce((a, { f }) => a + f.plus, 0);
  const totalMinus = activeFiles.reduce((a, { f }) => a + f.minus, 0);
  const clearedUnion = new Set(activeFiles.flatMap(({ f }) => [...f.clearedKeys]));
  const clearedCount =
    state.offFiles.size === 0 && typeof model.plan.endstate?.findings_cured === 'number'
      ? model.plan.endstate.findings_cured
      : clearedUnion.size || activeFiles.reduce((a, { f }) => a + f.clears, 0);

  const meta = el(
    'div',
    'patch-meta',
    el('h1', 'heading', 'Clears ' + clearedCount + ' of ' + model.visible.length + ' findings'),
    el('p', 'sub', count(activeFiles.length, 'file') + ', ', el('span', 'plus', '+' + totalPlus), ' ', el('span', 'minus', '−' + totalMinus)),
  );
  const splitBtn = el('button', 'btn', state.splitDiff ? 'Unified view' : 'Split view');
  splitBtn.type = 'button';
  splitBtn.onclick = () => { state.splitDiff = !state.splitDiff; render(); };

  const copyBtn = el('button', 'btn', state.copiedPatch ? 'Copied' : 'Copy patch');
  copyBtn.type = 'button';
  copyBtn.disabled = !activeFiles.length;
  copyBtn.onclick = () => {
    state.copiedPatch = true;
    copyAndNotify(buildPatchString(activeFiles.map(x => x.f)), 'Copied patch', render);
  };

  const dlBtn = el('button', 'btn btn-primary', 'Download patch');
  dlBtn.type = 'button';
  dlBtn.disabled = !activeFiles.length;
  dlBtn.onclick = () => downloadPatchFile(activeFiles.map(x => x.f), model.view?.repo || model.data.repo);

  shell.append(el('div', 'bar bar-patch', meta, splitBtn, copyBtn, dlBtn));

  const main = el('main', 'pane');
  main.id = 'results';
  main.tabIndex = -1;
  const pad = el('div', 'pad pad-stack');
  if (!activeFiles.length) {
    pad.append(el('div', CLS_EMPTY, 'Select at least one file to preview or download the patch.'));
  } else {
    for (const { f, i } of activeFiles) pad.append(buildPatchCard(f, i, ctx));
  }
  main.append(pad);
  shell.append(el('div', 'panes panes-patch', buildPatchSidebar(ctx), main));
  app.replaceChildren(shell);
}

function stepFindingSelection(delta, ctx) {
  const { model, state, ui } = ctx;
  const flat = filteredGroups(model, state).flatMap(g => g.items);
  const idx = flat.findIndex(f => f.index === state.selectedIdx);
  const target = idx >= 0 ? flat[idx + delta] : undefined;
  if (!target) return false;
  state.selectedIdx = target.index;
  state.copiedFinding = null;
  const panes = ui.app.querySelector('.panes');
  if (panes) renderFindingsBody(panes, ctx);
  return true;
}

const NAV_KEYS = { j: 1, ArrowDown: 1, k: -1, ArrowUp: -1 };

function handleKeydown(e, ctx) {
  const { state, ui, render } = ctx;
  const active = document.activeElement;
  if (active?.tagName === 'INPUT' || active?.tagName === 'TEXTAREA') {
    if (e.key === 'Escape') {
      if (state.q) { state.q = ''; render(); }
      active.blur();
    }
    return;
  }
  if (e.key === '/' && state.page === PAGE_FINDINGS && ui.searchInput) {
    e.preventDefault();
    ui.searchInput.focus();
    return;
  }
  if (e.key === 'Escape' && state.phoneView === 'reader') {
    state.phoneView = 'list';
    render();
    return;
  }
  const delta = state.page === PAGE_FINDINGS ? (NAV_KEYS[e.key] ?? 0) : 0;
  if (delta && stepFindingSelection(delta, ctx)) e.preventDefault();
}

function applyLocationHash(model, state) {
  const h = location.hash;
  if (h === '#patch' && model.patchFiles.length) {
    state.page = PAGE_PATCH;
    return;
  }
  const m = h.match(HASH_FINDING_RE);
  if (!m) return;
  const rawIdx = Number(m[1]);
  const found = model.visible.find(f => f.index === (model.aliases.get(rawIdx) ?? rawIdx));
  if (!found) return;
  state.page = PAGE_FINDINGS;
  state.selectedIdx = found.index;
  state.inlineOpen = found.index;
  state.phoneView = 'reader';
}

const viewOps = {
  renderInline(ctx) {
    renderInline(ctx);
  },
  renderFindings(ctx) {
    renderFindingsPage(ctx);
  },
  renderPatch(ctx) {
    renderPatchPage(ctx);
  },
};

async function boot() {
  const app = document.getElementById('app');
  if (!app) return;
  const { data, view } = await compactOps.loadPayloads();

  const hostStyle = getComputedStyle(document.documentElement);
  const embedded =
    window.self !== window.top ||
    Boolean(hostStyle.getPropertyValue('--foreground') && hostStyle.getPropertyValue('--background'));
  document.documentElement.classList.toggle('embedded', embedded);
  document.documentElement.classList.add('js-ready');

  const model = modelOps.unpack(data, view);
  const state = {
    theme: detectDarkHost() ? 'dark' : 'light',
    page: PAGE_FINDINGS,
    lens: '',
    q: '',
    selectedIdx: model.visible[0]?.index ?? null,
    phoneView: 'list',
    expandedGroups: new Set(),
    copiedFinding: null,
    offFiles: new Set(),
    shutFiles: new Set(model.patchFiles.length > 8 ? model.patchFiles.map((_, i) => i).slice(4) : []),
    splitDiff: false,
    copiedPatch: false,
    inlineOpen: model.visible[0]?.index ?? null,
    inlineTab: null,
    inlineAll: false,
  };
  const ui = { app, searchInput: null, listScrollTop: 0 };
  const applyTheme = () => {
    app.style.colorScheme = state.theme;
    document.documentElement.style.colorScheme = state.theme;
  };
  const ctx = { app, model, state, ui, applyTheme, render: () => {} };
  ctx.render = () => {
    if (embedded) viewOps.renderInline(ctx);
    else if (state.page === PAGE_PATCH && model.patchFiles.length) viewOps.renderPatch(ctx);
    else viewOps.renderFindings(ctx);
  };

  applyLocationHash(model, state);
  applyTheme();

  const ac = new AbortController();
  if (!embedded) {
    window.addEventListener('keydown', e => handleKeydown(e, ctx), { signal: ac.signal });
  }
  window.addEventListener('hashchange', () => { applyLocationHash(model, state); ctx.render(); }, { signal: ac.signal });
  window.addEventListener('pagehide', () => ac.abort(), { once: true });

  ctx.render();
}

void boot();
