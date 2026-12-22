'use strict';

export const FILTER_PATCH = 'patch';
export const LENSES = [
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
export const FILE_BATCH = 60;
export const INLINE_FILES_DEFAULT = 5;

const HUNK_HEAD_RE = /^@@ -(\d+)(?:,\d+)? \+(\d+)(?:,\d+)? @@/;
const STEP_AT_RE = /\s+at\s+\S+:\d+(?::\d+)?\s*$/i;
const MULTI_SPACE_RE = /\s+/g;
const SITE_RULES = [
  [['promise', 'await'], 'Unhandled'],
  [['cast', 'assertion', 'any'], 'Cast'],
  [['swallow', 'catch', 'error'], 'Swallowed'],
  [['time', 'timer', 'sleep'], 'Wait'],
  [['comment', 'doc', 'markdown'], 'Comment'],
  [['cycle'], 'Cycle'],
];

export const compactOps = {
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
    const banner = document.createElement('div');
    banner.className = 'boot-error';
    banner.setAttribute('role', 'alert');
    const title = document.createElement('h2');
    title.textContent = 'Could not decode report';
    const body = document.createElement('p');
    body.textContent = message;
    banner.append(title, body);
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

export const textOps = {
  count(n, noun) {
    return n + ' ' + noun + (n === 1 ? '' : 's');
  },
  capitalize(s) {
    return s ? s.charAt(0).toUpperCase() + s.slice(1) : '';
  },
  clip(s, max) {
    if (!s || s.length <= max) return s ?? '';
    return s.slice(0, max - 1).trimEnd() + '…';
  },
  lensOf(f) {
    if (f.category && Object.hasOwn(LENS_BY_CATEGORY, f.category)) return LENS_BY_CATEGORY[f.category];
    return f.lane === 'shape' ? 'shape' : 'correctness';
  },
  makeIdentity(data, view) {
    const repo = view?.repo || data.repo || '';
    const branch = view?.branch || data.branch || '';
    const head = view?.head || (data.head ? String(data.head).slice(0, 7) : '') || (data.commit ? String(data.commit).slice(0, 7) : '');
    const parts = [repo, branch, head].filter(Boolean);
    return parts.length ? parts.join(', ') : (view?.identity || '');
  },
  cleanStepReason(step) {
    const text = typeof step === 'string' ? step : step?.text;
    if (!text) return undefined;
    const cleaned = String(text).replace(STEP_AT_RE, '').replaceAll('`', '').replace(MULTI_SPACE_RE, ' ').trim();
    return textOps.capitalize(textOps.clip(cleaned, 72));
  },
  siteLabel(f) {
    const hit = SITE_RULES.find(([keys]) => keys.some(k => f.rule.includes(k)));
    return hit ? hit[1] : 'At fault';
  },
  stepLabel(step, index, total) {
    const note = (step.note ?? '').trim();
    if (!note || note === 'read through here') {
      if (index === 0) return 'Created';
      return index === total - 1 ? 'Unhandled' : 'Step ' + (index + 1);
    }
    const low = note.toLowerCase();
    if (low.includes('created')) return 'Created';
    if (low.includes('reject')) return 'Rejects';
    if (low.includes('unhandled') || low.includes('dropped') || low.includes('never awaited')) return 'Unhandled';
    return textOps.capitalize(textOps.clip(note.replaceAll('`', ''), 32));
  },
  formatLoc(item) {
    if (!item.path) return 'Pull request';
    return item.span.line > 0 ? item.path + ':' + item.span.line + ':' + item.span.column : item.path;
  },
  appendTraceLines(lines, label, steps, input) {
    if (!steps?.length && input == null) return;
    lines.push('', input == null ? label : label + '  ' + input);
    for (const step of steps ?? []) {
      const vals = step.changes && Object.keys(step.changes).length ? [JSON.stringify(step.changes)] : [];
      lines.push([textOps.formatLoc(step), step.note, ...vals].join('  '));
    }
  },
  findingText(f) {
    const lines = [textOps.formatLoc(f) + '  ' + f.priority + ' ' + f.rule, f.message];
    for (const other of f.also ?? []) lines.push(textOps.formatLoc(other) + '  ' + other.priority + ' ' + other.rule);
    if (f.source) lines.push(f.source.trimStart());
    textOps.appendTraceLines(lines, 'Failure', f.trace, f.traceInput);
    if (f.evidence?.safe) textOps.appendTraceLines(lines, 'Safe case', f.evidence.safe.trace, f.evidence.safe.traceInput);
    if (f.evidence?.reason) lines.push(f.evidence.reason);
    const witnesses = [f, ...(f.also ?? [])].flatMap(item => item.witness ?? []);
    for (const w of witnesses) lines.push(textOps.formatLoc(w) + '  ' + w.note);
    return lines.join('\n');
  },
  fileIssuesText(fg, findings) {
    return findings.map(textOps.findingText).join('\n\n') || fg.path;
  },
  ruleTitle(rule, ruleMap) {
    const summary = ruleMap[rule];
    if (summary) return textOps.capitalize(textOps.clip(summary.replaceAll('`', ''), 68));
    return textOps.capitalize(rule.replaceAll('-', ' '));
  },
};

export const patchParseOps = {
  pushHunkLine(st, line) {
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
  },
  parseHunk(hunk) {
    const raw = hunk.split('\n');
    const head = raw[0]?.match(HUNK_HEAD_RE);
    if (!head) return null;
    const st = { oldNo: Number(head[1]), newNo: Number(head[2]), lines: [], minLine: Infinity, maxLine: 0, firstChanged: 0, plus: 0, minus: 0 };
    for (let i = 1; i < raw.length; i++) {
      const line = raw[i];
      if ((!line.length && i === raw.length - 1) || line.startsWith('\\')) continue;
      patchParseOps.pushHunkLine(st, line);
    }
    return { lines: st.lines, minLine: st.minLine, maxLine: st.maxLine, firstChanged: st.firstChanged || Number(head[2]), plus: st.plus, minus: st.minus };
  },
  unifiedHunkLines(hunkLines) {
    return hunkLines.map(([oldNo, newNo, sign, body]) => [sign === '-' ? oldNo : newNo, sign, body]);
  },
  collectRun(hunkLines, start, sign, col) {
    const out = [];
    let i = start;
    while (i < hunkLines.length && hunkLines[i]?.[2] === sign) {
      const row = hunkLines[i];
      if (row) out.push([row[col], sign, row[3]]);
      i++;
    }
    return { out, next: i };
  },
  buildPatchString(files) {
    return files
      .map(pf => {
        const hdr = pf.header.endsWith('\n') ? pf.header : pf.header + '\n';
        const hunks = pf.hunks.map(h => (h.endsWith('\n') ? h : h + '\n')).join('');
        return hdr + hunks;
      })
      .join('');
  },
};

export const modelOps = {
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
  collectClearedKeys(fileMoves, moves) {
    const clearedKeys = new Set();
    let why = '';
    for (const mi of fileMoves) {
      const m = moves[mi];
      const ids = m.clearsIndices?.length ? m.clearsIndices.map(fi => 'i:' + fi) : (m.clears ?? []).map(k => 'k:' + k);
      for (const key of ids) clearedKeys.add(key);
      if (!why && m.steps?.length) why = textOps.cleanStepReason(m.steps[0]) ?? '';
    }
    return { clearedKeys, why };
  },
  buildPatchFiles(moves, plan, shortPath) {
    const patchById = new Map((plan.patches ?? []).map(p => [p.id, p]));
    const includedMoves = new Set(
      (plan.endstate?.included ?? []).map(id => plan.dag?.nodes?.[id]?.move).filter(m => m !== undefined),
    );
    const movesByFile = new Map();
    for (const mIdx of includedMoves) {
      if (moves[mIdx]) modelOps.registerMoveFiles(movesByFile, moves[mIdx], mIdx, patchById);
    }
    const endPatch = plan.endstate?.patchId ? patchById.get(plan.endstate.patchId) : null;
    const combinedRaw = endPatch?.files ?? (plan.patches ?? []).flatMap(p => p.files ?? []);
    return combinedRaw.map(pf => {
      const filePath = pf.path ?? pf.oldPath ?? '';
      const parsedHunks = (pf.hunks ?? []).map(patchParseOps.parseHunk).filter(Boolean);
      const plus = parsedHunks.reduce((a, h) => a + h.plus, 0);
      const minus = parsedHunks.reduce((a, h) => a + h.minus, 0);
      const fileMoves = movesByFile.get(filePath) ?? [];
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
    });
  },
  buildFileGroups(visible, patchFiles, shortPath) {
    const byPath = new Map();
    const lensCounts = {};
    const ensure = path => {
      let g = byPath.get(path);
      if (!g) {
        g = { path, displayPath: path ? shortPath(path) : 'Pull request', patch: null, patchIdx: -1, findings: [], priority: 'P4', topImpact: 0, lenses: new Set() };
        byPath.set(path, g);
      }
      return g;
    };
    for (let i = 0; i < patchFiles.length; i++) {
      const pf = patchFiles[i];
      const g = ensure(pf.path);
      g.patch = pf;
      g.patchIdx = i;
    }
    for (const f of visible) {
      const l = textOps.lensOf(f);
      lensCounts[l] = (lensCounts[l] ?? 0) + 1;
      const g = ensure(f.path);
      g.findings.push(f);
      g.lenses.add(l);
      if ((PRIO_RANK[f.priority] ?? 9) < (PRIO_RANK[g.priority] ?? 9)) g.priority = f.priority;
      if ((f.impact ?? 0) > g.topImpact) g.topImpact = f.impact ?? 0;
    }
    const groups = [...byPath.values()];
    for (const g of groups) {
      g.findings.sort((a, b) => (PRIO_RANK[a.priority] ?? 9) - (PRIO_RANK[b.priority] ?? 9) || a.span.line - b.span.line);
    }
    groups.sort((a, b) =>
      Number(Boolean(b.patch)) - Number(Boolean(a.patch)) ||
      (PRIO_RANK[a.priority] ?? 9) - (PRIO_RANK[b.priority] ?? 9) ||
      b.topImpact - a.topImpact ||
      b.findings.length - a.findings.length ||
      a.path.localeCompare(b.path),
    );
    return { fileGroups: groups, lensCounts };
  },
  unpack(data, view) {
    const findings = data.findings ?? [];
    const moves = data.moves ?? [];
    const plan = data.plan ?? { patches: [], dag: { nodes: [] }, endstate: { included: [], patchId: null } };
    const pathMap = view?.paths ?? {};
    const ruleMap = view?.rules ?? {};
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
    const patchFiles = modelOps.buildPatchFiles(moves, plan, shortPath);
    const { fileGroups, lensCounts } = modelOps.buildFileGroups(visible, patchFiles, shortPath);
    return { data, view, plan, ruleMap, visible, aliases, shortPath, patchFiles, fileGroups, lensCounts };
  },
  isFindingFixed(f, patch) {
    if (!patch) return false;
    return patch.clearedKeys.has('i:' + f.index) || patch.clearedKeys.has('k:' + f.key);
  },
  summarizeActivePatch(model, state) {
    const activeFiles = model.patchFiles.map((f, i) => ({ f, i })).filter(({ i }) => !state.offFiles.has(i));
    const totalPlus = activeFiles.reduce((a, { f }) => a + f.plus, 0);
    const totalMinus = activeFiles.reduce((a, { f }) => a + f.minus, 0);
    const clearedUnion = new Set(activeFiles.flatMap(({ f }) => [...f.clearedKeys]));
    const clearedCount =
      state.offFiles.size === 0 && typeof model.plan.endstate?.findings_cured === 'number'
        ? model.plan.endstate.findings_cured
        : clearedUnion.size || activeFiles.reduce((a, { f }) => a + f.clears, 0);
    return { activeFiles, totalPlus, totalMinus, clearedCount };
  },
  findingsForFile(fg, state) {
    const isLens = state.filter && state.filter !== FILTER_PATCH;
    return isLens ? fg.findings.filter(f => textOps.lensOf(f) === state.filter) : fg.findings;
  },
  filteredFiles(model, state) {
    const term = state.q.trim().toLowerCase();
    return model.fileGroups.filter(fg => {
      if (state.filter === FILTER_PATCH && !fg.patch) return false;
      if (state.filter && state.filter !== FILTER_PATCH && !fg.lenses.has(state.filter)) return false;
      if (!term) return true;
      const hay = fg.path + ' ' + (fg.patch?.why ?? '') + ' ' + fg.findings.map(f => f.rule + ' ' + f.message).join(' ');
      return hay.toLowerCase().includes(term);
    });
  },
  contextLines(win, faultLine, fallbackSource) {
    if (win?.lines.length) {
      return win.lines.map((txt, idx) => {
        const no = win.start + idx;
        return [no, no === faultLine ? '!' : '', txt];
      });
    }
    return [[faultLine, '!', fallbackSource ?? '']];
  },
  framesForFinding(f, model) {
    if (f.trace?.length) {
      const out = [];
      let prevLoc = '';
      for (let i = 0; i < f.trace.length; i++) {
        const step = f.trace[i];
        const key = step.path + ':' + step.span.line;
        if (key === prevLoc) continue;
        prevLoc = key;
        out.push({
          label: textOps.stepLabel(step, i, f.trace.length),
          loc: model.shortPath(step.path) + ':' + step.span.line,
          lines: modelOps.contextLines(step._win, step.span.line, step.source),
        });
      }
      return out;
    }
    const out = [];
    if (f.path && f.span.line > 0) {
      out.push({
        label: textOps.siteLabel(f),
        loc: model.shortPath(f.path) + ':' + f.span.line,
        lines: modelOps.contextLines(f._win, f.span.line, f.source),
      });
    }
    const seen = new Set([f.path + ':' + f.span.line]);
    for (const w of (f.witness ?? []).slice(0, 3)) {
      if (!w.path || !w.span.line) continue;
      const key = w.path + ':' + w.span.line;
      if (seen.has(key)) continue;
      seen.add(key);
      out.push({
        label: textOps.capitalize(textOps.clip((w.note ?? 'Witness').replaceAll('`', ''), 36)),
        loc: model.shortPath(w.path) + ':' + w.span.line,
        lines: modelOps.contextLines(w._win, w.span.line, ''),
      });
    }
    return out;
  },
};
