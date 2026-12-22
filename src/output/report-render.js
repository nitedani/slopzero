'use strict';

import {
  FILE_BATCH,
  FILTER_PATCH,
  INLINE_FILES_DEFAULT,
  LENSES,
  modelOps,
  patchParseOps,
  textOps,
} from './report-model.js';

const SVG_NS = document.getElementById('symbol')?.namespaceURI;
const ATTR_LABEL = 'aria-label';
const ATTR_CURRENT = 'aria-current';
const CLS_EMPTY = 'empty-msg';
const TOKEN_RE = /(\/\/.*$)|('(?:[^'\\]|\\.)*'|"(?:[^"\\]|\\.)*"|`[^`]*`)|\b(import|export|from|const|let|var|return|if|else|for|while|switch|case|break|continue|function|class|new|async|await|as|try|catch|finally|throw|void|typeof|instanceof|in|of|true|false|null|undefined|any|unknown|never|type|interface|readonly)\b|([A-Za-z_$][\w$]*)(?=\()/g;
const RGBA_RE = /rgba?\((\d+),\s*(\d+),\s*(\d+)(?:,\s*([\d.]+))?/;
const BREAK_OP_RE = /([.(,\/])/g;
const INLINE_CODE_RE = /(`[^`]+`)/g;
const LINE_STYLE = {
  '!': ['ln ln-hit', 'sg', ''],
  '-': ['ln ln-del', 'sg sg-del', '−'],
  '+': ['ln ln-add', 'sg sg-add', '+'],
};

const domOps = {
  el(tag, className, ...children) {
    const node = document.createElement(tag);
    if (className) node.className = className;
    for (const child of children) {
      if (child != null && child !== false) node.append(child);
    }
    return node;
  },
  logoSvg() {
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
  },
  chevronSvg(open) {
    const svg = document.createElementNS(SVG_NS, 'svg');
    svg.setAttribute('aria-hidden', 'true');
    svg.setAttribute('viewBox', '0 0 24 24');
    svg.setAttribute('class', open ? 'chev chev-open' : 'chev');
    const p = document.createElementNS(SVG_NS, 'path');
    p.setAttribute('d', 'm9 5 7 7-7 7');
    svg.append(p);
    return svg;
  },
  announce(msg) {
    const box = document.getElementById('feedback');
    if (box) box.textContent = msg;
  },
  copyAndNotify(text, message, onDone) {
    if (navigator.clipboard?.writeText) {
      void navigator.clipboard.writeText(text).catch(() => undefined);
    }
    domOps.announce(message);
    onDone();
  },
  downloadPatchFile(files, repoName) {
    const blob = new Blob([patchParseOps.buildPatchString(files)], { type: 'text/x-diff;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const a = domOps.el('a');
    a.href = url;
    a.download = (repoName || 'slopzero') + '.patch';
    document.body.append(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    domOps.announce('Downloaded patch');
  },
  renderInlineText(parent, text) {
    const parts = String(text ?? '').split(INLINE_CODE_RE);
    for (const part of parts) {
      if (!part) continue;
      if (part.startsWith('`') && part.endsWith('`') && part.length > 2) {
        parent.append(domOps.el('code', '', part.slice(1, -1)));
      } else {
        parent.append(document.createTextNode(part));
      }
    }
    return parent;
  },
  appendBreakableText(parent, chunk) {
    const parts = chunk.split(BREAK_OP_RE);
    for (let i = 0; i < parts.length; i++) {
      const part = parts[i];
      if (!part) continue;
      parent.append(document.createTextNode(part));
      if (i % 2 === 1 && i < parts.length - 1) parent.append(document.createElement('wbr'));
    }
  },
  tokenClass(m, isProp) {
    if (isProp) return 't-fn';
    if (m[1] !== undefined) return 't-cmt';
    if (m[2] !== undefined) return 't-str';
    if (m[3] !== undefined) return 't-kw';
    if (m[4] !== undefined) return 't-fn';
    return '';
  },
  renderTokens(parent, text) {
    let last = 0;
    TOKEN_RE.lastIndex = 0;
    let m;
    while ((m = TOKEN_RE.exec(text)) !== null) {
      if (m.index > last) domOps.appendBreakableText(parent, text.slice(last, m.index));
      const isProp = m.index > 0 && text[m.index - 1] === '.' && m[3] !== undefined;
      const cls = domOps.tokenClass(m, isProp);
      parent.append(cls ? domOps.el('span', cls, m[0]) : document.createTextNode(m[0]));
      last = m.index + m[0].length;
    }
    if (last < text.length) domOps.appendBreakableText(parent, text.slice(last));
  },
  openCodeContainer(lines, className) {
    const nonEmpty = lines.filter(([, , t]) => t.trim().length > 0);
    const indent = nonEmpty.length ? Math.min(...nonEmpty.map(([, , t]) => t.length - t.trimStart().length)) : 0;
    return { indent, node: domOps.el('div', className) };
  },
  buildCodeLine(no, sign, raw, indent) {
    const [cls, sgCls, sgChar] = LINE_STYLE[sign] ?? ['ln', 'sg', ''];
    const src = domOps.el('span', 'src');
    domOps.renderTokens(src, raw.length >= indent ? raw.slice(indent) : raw);
    return domOps.el('div', cls, domOps.el('span', 'no', no ? String(no) : ''), domOps.el('span', sgCls, sgChar), src);
  },
  renderCodeBlock(lines, isLast) {
    const { indent, node } = domOps.openCodeContainer(lines, isLast ? 'code last' : 'code');
    for (const [no, sign, raw] of lines) node.append(domOps.buildCodeLine(no, sign, raw, indent));
    return node;
  },
  buildFilterButtons(model, state, onPick) {
    const buttons = [];
    const add = (id, label, n) => {
      const on = state.filter === id;
      const btn = domOps.el('button', on ? 'tab on' : 'tab', label, n != null ? domOps.el('span', 'sub', String(n)) : null);
      btn.type = 'button';
      btn.setAttribute('aria-pressed', String(on));
      btn.onclick = () => onPick(id);
      buttons.push(btn);
    };
    if (model.patchFiles.length) add(FILTER_PATCH, 'With patch', model.patchFiles.length);
    add('', 'All files', model.fileGroups.length);
    for (const [id, label] of LENSES) {
      if (model.lensCounts[id]) add(id, label, model.lensCounts[id]);
    }
    return buttons;
  },
  buildPatchCheckbox(fg, ctx, onToggle) {
    if (!fg.patch) return domOps.el('span', 'file-cb-gap');
    const { state } = ctx;
    const cb = domOps.el('input', 'file-cb');
    cb.type = 'checkbox';
    cb.checked = !state.offFiles.has(fg.patchIdx);
    cb.setAttribute(ATTR_LABEL, 'Include ' + fg.displayPath + ' in patch');
    cb.onchange = () => {
      if (cb.checked) state.offFiles.delete(fg.patchIdx);
      else state.offFiles.add(fg.patchIdx);
      state.copiedKey = null;
      onToggle();
    };
    return cb;
  },
};

export function detectDarkHost() {
  const probe = domOps.el('div');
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
      const del = patchParseOps.collectRun(hunkLines, i, '-', 0);
      const add = patchParseOps.collectRun(hunkLines, del.next, '+', 1);
      i = add.next;
      const n = Math.max(del.out.length, add.out.length);
      for (let k = 0; k < n; k++) pairs.push([del.out[k] ?? null, add.out[k] ?? null]);
    }
    return pairs;
  },
  renderUnified(hunks) {
    const { indent, node } = domOps.openCodeContainer(hunks.flatMap(h => patchParseOps.unifiedHunkLines(h.lines)), 'code last');
    for (let hi = 0; hi < hunks.length; hi++) {
      if (hi > 0) node.append(domOps.el('div', 'hunk-gap', domOps.el('span', 'no', '...'), domOps.el('span', 'sg', ''), domOps.el('span', '', '')));
      for (const [no, sign, raw] of patchParseOps.unifiedHunkLines(hunks[hi].lines)) {
        node.append(domOps.buildCodeLine(no, sign, raw, indent));
      }
    }
    return node;
  },
  renderSplitCell(cell, indent) {
    if (!cell) return domOps.el('div', 'ln ln-empty', domOps.el('span', 'no', ''), domOps.el('span', 'sg', ''), domOps.el('span', 'src', ''));
    return domOps.buildCodeLine(cell[0], cell[1], cell[2], indent);
  },
  renderSplit(hunks) {
    const { indent, node } = domOps.openCodeContainer(hunks.flatMap(h => patchParseOps.unifiedHunkLines(h.lines)), 'split-table');
    for (let hi = 0; hi < hunks.length; hi++) {
      if (hi > 0) {
        const gapCell = () => domOps.el('div', 'hunk-gap', domOps.el('span', 'no', '...'), domOps.el('span', 'sg', ''), domOps.el('span', '', ''));
        node.append(domOps.el('div', 'split-gap', gapCell(), gapCell()));
      }
      for (const [left, right] of diffOps.pairSplitHunk(hunks[hi].lines)) {
        node.append(domOps.el('div', 'split-row', diffOps.renderSplitCell(left, indent), diffOps.renderSplitCell(right, indent)));
      }
    }
    return node;
  },
};

const issueOps = {
  buildIssueFrames(f, model) {
    const out = [];
    const frames = modelOps.framesForFinding(f, model);
    for (let i = 0; i < frames.length; i++) {
      const fr = frames[i];
      if (frames.length > 1) {
        out.push(domOps.el('div', 'fr', domOps.el('span', 'fr-label', fr.label), domOps.el('span', 'mono loc push nowrap', fr.loc)));
      }
      out.push(domOps.renderCodeBlock(fr.lines, i === frames.length - 1));
    }
    return out;
  },
  buildIssuePanel(f, patch, ctx, refresh) {
    const { model, state } = ctx;
    const fixed = modelOps.isFindingFixed(f, patch);
    const copyBtn = domOps.el('button', 'btn btn-sm', state.copiedKey === 'f:' + f.index ? 'Copied' : 'Copy');
    copyBtn.type = 'button';
    copyBtn.onclick = () => {
      state.copiedKey = 'f:' + f.index;
      domOps.copyAndNotify(textOps.findingText(f), 'Copied finding', refresh);
    };

    const title = textOps.ruleTitle(f.rule, model.ruleMap);
    const head = domOps.el(
      'div',
      'fr',
      domOps.el('span', 'fr-label cut fr-title', title),
      domOps.el('span', 'mono sub cut fr-rule', f.rule),
      f.span.line > 0 ? domOps.el('span', 'mono loc nowrap', ':' + f.span.line) : null,
      fixed ? domOps.el('span', 'fx', 'Fixed') : null,
      domOps.el('span', 'sub nowrap', f.priority),
      copyBtn,
    );
    const panel = domOps.el('section', 'panel', head);

    const msg = textOps.capitalize(f.message || '');
    const help = f.help && f.help !== f.message ? textOps.capitalize(f.help) : '';
    const sep = msg && !/[.!?…]$/.test(msg) ? '. ' : ' ';
    const bodyText = msg && help && !msg.toLowerCase().includes(help.toLowerCase()) ? msg + sep + help : (help || msg);
    if (bodyText && bodyText.toLowerCase() !== title.toLowerCase()) {
      panel.append(domOps.renderInlineText(domOps.el('div', 'issue-msg'), bodyText));
    }
    panel.append(...issueOps.buildIssueFrames(f, model));
    if (f.traceInput) panel.append(domOps.el('div', 'reader-note', 'Failing input: ', domOps.el('code', '', f.traceInput)));
    if (f.evidence?.reason) panel.append(domOps.renderInlineText(domOps.el('div', 'reader-note'), f.evidence.reason));
    if (f.also?.length) panel.append(domOps.el('div', 'reader-note', 'Also matched: ', domOps.el('code', '', f.also.map(a => a.rule).join(', '))));
    return panel;
  },
};

export const inlineOps = {
  buildHeader(ctx) {
    const { model, state } = ctx;
    const summary = modelOps.summarizeActivePatch(model, state);
    const title = model.patchFiles.length
      ? 'Clears ' + summary.clearedCount + ' of ' + model.visible.length + ' across ' + textOps.count(summary.activeFiles.length, 'file')
      : model.visible.length
        ? textOps.count(model.visible.length, 'finding') + ' in ' + textOps.count(model.fileGroups.length, 'file')
        : 'No findings';
    return domOps.el(
      'div',
      'bar bar-inline',
      domOps.logoSvg(),
      domOps.el('span', 'ttl cut', title),
      domOps.el('span', 'sub hidn cut', model.view?.repo || model.data.repo || ''),
    );
  },
  buildDrawerTabs(fg, issues, activeTab, ctx) {
    const { state, render } = ctx;
    const tabs = domOps.el('div', 'tabs in');
    if (fg.patch) {
      const pBtn = domOps.el('button', activeTab === 'patch' ? 'tab on' : 'tab', 'Patch');
      pBtn.type = 'button';
      pBtn.setAttribute('aria-pressed', String(activeTab === 'patch'));
      pBtn.onclick = () => { state.inlineTab = 'patch'; render(); };
      tabs.append(pBtn);
    }
    if (issues.length) {
      const iBtn = domOps.el('button', activeTab === 'issues' ? 'tab on' : 'tab', 'Issues', domOps.el('span', 'sub', String(issues.length)));
      iBtn.type = 'button';
      iBtn.setAttribute('aria-pressed', String(activeTab === 'issues'));
      iBtn.onclick = () => { state.inlineTab = 'issues'; render(); };
      tabs.append(iBtn);
    }
    if (fg.patch && activeTab === 'patch') {
      const spBtn = domOps.el('button', 'btn btn-sm push hidn', state.splitDiff ? 'Unified' : 'Split');
      spBtn.type = 'button';
      spBtn.onclick = () => { state.splitDiff = !state.splitDiff; render(); };
      tabs.append(spBtn);
    }
    return tabs;
  },
  buildDrawer(fg, ctx) {
    const { state, render } = ctx;
    const activeTab = state.inlineTab === 'issues' || !fg.patch ? 'issues' : 'patch';
    const issues = modelOps.findingsForFile(fg, state);
    const drawer = domOps.el('div', 'inline-drawer', inlineOps.buildDrawerTabs(fg, issues, activeTab, ctx));
    if (activeTab === 'patch' && fg.patch) {
      const grid = domOps.el('div', state.splitDiff ? 'diff-grid diff-grid-split' : 'diff-grid');
      grid.append(state.splitDiff ? diffOps.renderSplit(fg.patch.parsedHunks) : diffOps.renderUnified(fg.patch.parsedHunks));
      const cpFile = domOps.el('button', 'btn btn-sm', state.copiedKey === 'p:' + fg.path ? 'Copied' : 'Copy file patch');
      cpFile.type = 'button';
      cpFile.onclick = () => {
        state.copiedKey = 'p:' + fg.path;
        domOps.copyAndNotify(patchParseOps.buildPatchString([fg.patch]), 'Copied file patch', render);
      };
      drawer.append(grid, domOps.el('div', 'cap last', domOps.el('span', '', fg.patch.why || fg.path), cpFile));
      return drawer;
    }
    for (const f of issues.slice(0, 6)) drawer.append(domOps.el('div', 'inline-issue', issueOps.buildIssuePanel(f, fg.patch, ctx, render)));
    if (issues.length > 6) drawer.append(domOps.el('div', 'reader-note', '+' + (issues.length - 6) + ' more issues in ' + fg.displayPath));
    return drawer;
  },
  buildFileRow(fg, ctx) {
    const { state, render } = ctx;
    const isOpen = state.inlineOpenPath === fg.path;
    const stats = fg.patch
      ? domOps.el('span', 'mono nowrap', domOps.el('span', 'plus', '+' + fg.patch.plus), ' ', domOps.el('span', 'minus', '−' + fg.patch.minus))
      : null;
    const issues = modelOps.findingsForFile(fg, state);
    const meta = domOps.el(
      'span',
      'file-meta',
      stats,
      issues.length ? domOps.el('span', 'file-count hidn', textOps.count(issues.length, 'issue')) : null,
      domOps.el('span', 'sub nowrap', fg.priority),
      domOps.chevronSvg(isOpen),
    );
    const btn = domOps.el('button', 'file-btn', domOps.el('span', 'mono cut file-name', fg.displayPath), meta);
    btn.type = 'button';
    btn.setAttribute('aria-expanded', String(isOpen));
    btn.title = fg.path;
    btn.onclick = () => {
      state.inlineOpenPath = isOpen ? null : fg.path;
      state.inlineTab = fg.patch ? 'patch' : 'issues';
      render();
    };
    const row = domOps.el('div', isOpen ? 'file-item cur' : 'file-item', domOps.buildPatchCheckbox(fg, ctx, render), btn);
    const wrap = domOps.el('div', 'inline-file', row);
    if (isOpen) wrap.append(inlineOps.buildDrawer(fg, ctx));
    return wrap;
  },
  buildFooter(files, ctx) {
    const { model, state, render } = ctx;
    const hasMore = files.length > INLINE_FILES_DEFAULT;
    if (!hasMore && !model.patchFiles.length) return null;
    const foot = domOps.el('div', 'bar last inline-foot');
    if (hasMore) {
      const moreBtn = domOps.el('button', 'btn', state.inlineAll ? 'Show less' : 'Show more (' + files.length + ')');
      moreBtn.type = 'button';
      moreBtn.onclick = () => { state.inlineAll = !state.inlineAll; render(); };
      foot.append(moreBtn);
    }
    if (model.patchFiles.length) {
      const activeFiles = modelOps.summarizeActivePatch(model, state).activeFiles;
      const cpBtn = domOps.el('button', 'btn push', state.copiedKey === 'patch' ? 'Copied' : 'Copy patch, ' + textOps.count(activeFiles.length, 'file'));
      cpBtn.type = 'button';
      cpBtn.disabled = !activeFiles.length;
      cpBtn.onclick = () => {
        state.copiedKey = 'patch';
        domOps.copyAndNotify(patchParseOps.buildPatchString(activeFiles.map(x => x.f)), 'Copied patch', render);
      };
      const dlBtn = domOps.el('button', 'btn btn-primary', 'Download');
      dlBtn.type = 'button';
      dlBtn.disabled = !activeFiles.length;
      dlBtn.onclick = () => domOps.downloadPatchFile(activeFiles.map(x => x.f), model.view?.repo || model.data.repo);
      foot.append(cpBtn, dlBtn);
    }
    return foot;
  },
  render(ctx) {
    const { app, model, state, render } = ctx;
    const panel = domOps.el('div', 'panel', inlineOps.buildHeader(ctx));
    if (!model.fileGroups.length) {
      panel.append(domOps.el('div', CLS_EMPTY, textOps.count(model.data.files?.analyzed ?? 0, 'file') + ' analyzed, 0 findings'));
      app.replaceChildren(panel);
      return;
    }

    const filt = domOps.el('div', 'tabs filt', ...domOps.buildFilterButtons(model, state, id => {
      state.filter = id;
      const next = modelOps.filteredFiles(model, state)[0];
      state.inlineOpenPath = next?.path ?? null;
      state.inlineTab = next?.patch ? 'patch' : 'issues';
      render();
    }));
    filt.setAttribute('role', 'group');
    filt.setAttribute(ATTR_LABEL, 'Filter files');
    panel.append(filt);

    const files = modelOps.filteredFiles(model, state);
    if (!files.length) {
      panel.append(domOps.el('div', CLS_EMPTY, 'No files in this filter'));
    } else {
      const shown = state.inlineAll ? files.slice(0, FILE_BATCH) : files.slice(0, INLINE_FILES_DEFAULT);
      for (const fg of shown) panel.append(inlineOps.buildFileRow(fg, ctx));
    }
    const foot = inlineOps.buildFooter(files, ctx);
    if (foot) panel.append(foot);
    app.replaceChildren(panel);
  },
};

export const standaloneOps = {
  buildTopBar(ctx) {
    const { model, state, applyTheme, render } = ctx;
    const actions = domOps.el('div', 'bar-actions');
    if (model.patchFiles.length) {
      const activeFiles = modelOps.summarizeActivePatch(model, state).activeFiles;
      const splitBtn = domOps.el('button', 'btn wide', state.splitDiff ? 'Unified view' : 'Split view');
      splitBtn.type = 'button';
      splitBtn.onclick = () => { state.splitDiff = !state.splitDiff; render(); };

      const copyBtn = domOps.el('button', 'btn', state.copiedKey === 'patch' ? 'Copied' : 'Copy patch');
      copyBtn.type = 'button';
      copyBtn.disabled = !activeFiles.length;
      copyBtn.onclick = () => {
        state.copiedKey = 'patch';
        domOps.copyAndNotify(patchParseOps.buildPatchString(activeFiles.map(x => x.f)), 'Copied patch', render);
      };

      const dlBtn = domOps.el('button', 'btn btn-primary', 'Download patch');
      dlBtn.type = 'button';
      dlBtn.disabled = !activeFiles.length;
      dlBtn.onclick = () => domOps.downloadPatchFile(activeFiles.map(x => x.f), model.view?.repo || model.data.repo);
      actions.append(splitBtn, copyBtn, dlBtn);
    }
    const themeBtn = domOps.el('button', 'btn wide', state.theme === 'dark' ? 'Light' : 'Dark');
    themeBtn.type = 'button';
    themeBtn.onclick = () => {
      state.theme = state.theme === 'dark' ? 'light' : 'dark';
      applyTheme();
      render();
    };
    actions.append(themeBtn);
    return domOps.el(
      'header',
      'bar top',
      domOps.logoSvg(),
      domOps.el('span', 'ttl brand-ttl', 'slopzero'),
      domOps.el('span', 'sub wide cut', textOps.makeIdentity(model.data, model.view)),
      actions,
    );
  },
  buildFileList(files, ctx, refreshBody) {
    const { model, state, ui, render } = ctx;
    const side = domOps.el('section', 'pane side');
    side.setAttribute(ATTR_LABEL, 'Files');
    side.onscroll = () => { ui.listScrollTop = side.scrollTop; };

    if (model.patchFiles.length) {
      const { activeFiles, totalPlus, totalMinus, clearedCount } = modelOps.summarizeActivePatch(model, state);
      side.append(
        domOps.el(
          'div',
          'side-summary',
          domOps.el('span', 'cut', domOps.el('strong', '', 'Clears ' + clearedCount), ' of ' + model.visible.length + ' across ' + textOps.count(activeFiles.length, 'file')),
          domOps.el('span', 'mono nowrap', domOps.el('span', 'plus', '+' + totalPlus), ' ', domOps.el('span', 'minus', '−' + totalMinus)),
        ),
      );
    }
    if (!model.fileGroups.length) {
      side.append(domOps.el('div', CLS_EMPTY, 'No findings (' + textOps.count(model.data.files?.analyzed ?? 0, 'file') + ' analyzed)'));
      return side;
    }
    if (!files.length) {
      side.append(domOps.el('div', CLS_EMPTY, 'No files match this filter'));
      return side;
    }

    const shown = state.showAllFiles ? files : files.slice(0, FILE_BATCH);
    for (const fg of shown) {
      const isCur = fg.path === state.selectedPath;
      const stats = fg.patch
        ? domOps.el('span', 'mono nowrap', domOps.el('span', 'plus', '+' + fg.patch.plus), ' ', domOps.el('span', 'minus', '−' + fg.patch.minus))
        : null;
      const issueCount = modelOps.findingsForFile(fg, state).length;
      const btn = domOps.el(
        'button',
        'file-btn',
        domOps.el('span', 'mono cut file-name', fg.displayPath),
        domOps.el('span', 'file-meta', stats, issueCount ? domOps.el('span', 'file-count', String(issueCount)) : null, domOps.el('span', 'sub nowrap', fg.priority)),
      );
      btn.type = 'button';
      btn.setAttribute(ATTR_CURRENT, String(isCur));
      btn.title = fg.path;
      btn.onclick = () => {
        state.selectedPath = fg.path;
        state.phoneView = 'reader';
        const shell = ui.app.querySelector('.shell');
        shell?.classList.remove('v-list');
        shell?.classList.add('v-reader');
        refreshBody();
      };
      side.append(domOps.el('div', isCur ? 'file-item cur' : 'file-item', domOps.buildPatchCheckbox(fg, ctx, render), btn));
    }
    if (!state.showAllFiles && files.length > FILE_BATCH) {
      const more = domOps.el('button', 'row-more', 'Show ' + (files.length - FILE_BATCH) + ' more files');
      more.type = 'button';
      more.onclick = () => { state.showAllFiles = true; refreshBody(); };
      side.append(more);
    }
    return side;
  },
  buildFileReaderNav({ files, curIdx, cur, issues, ctx, refreshBody }) {
    const { state, ui } = ctx;
    const backBtn = domOps.el('button', 'btn narrow', 'Back');
    backBtn.type = 'button';
    backBtn.onclick = () => {
      state.phoneView = 'list';
      const shell = ui.app.querySelector('.shell');
      shell?.classList.remove('v-reader');
      shell?.classList.add('v-list');
    };
    const stepBtn = (label, target, disabled) => {
      const b = domOps.el('button', 'btn', label);
      b.type = 'button';
      b.disabled = disabled;
      b.onclick = () => {
        if (!target) return;
        state.selectedPath = target.path;
        refreshBody();
      };
      return b;
    };
    const copyAllBtn = domOps.el('button', 'btn push', state.copiedKey === 'file:' + cur.path ? 'Copied' : 'Copy for agent');
    copyAllBtn.type = 'button';
    copyAllBtn.onclick = () => {
      state.copiedKey = 'file:' + cur.path;
      domOps.copyAndNotify(textOps.fileIssuesText(cur, issues), 'Copied file issues', refreshBody);
    };
    return domOps.el('div', 'reader-nav', backBtn, stepBtn('Previous', files[curIdx - 1], curIdx <= 0), stepBtn('Next', files[curIdx + 1], curIdx >= files.length - 1), copyAllBtn);
  },
  buildFileReader(files, ctx, refreshBody) {
    const { model, state } = ctx;
    const reader = domOps.el('main', 'pane reader');
    reader.id = 'results';
    reader.tabIndex = -1;
    const pad = domOps.el('div', 'pad');
    const curIdx = files.findIndex(fg => fg.path === state.selectedPath);
    const cur = curIdx >= 0 ? files[curIdx] : null;

    if (!cur) {
      pad.append(
        domOps.el('h1', 'heading', model.fileGroups.length ? 'No matching files' : 'No findings'),
        domOps.el('p', 'help-lead', model.fileGroups.length ? 'Clear the search box or pick another filter.' : textOps.count(model.data.files?.analyzed ?? 0, 'file') + ' analyzed with zero findings.'),
      );
      reader.append(pad);
      return reader;
    }

    const issues = modelOps.findingsForFile(cur, state);
    pad.append(standaloneOps.buildFileReaderNav({ files, curIdx, cur, issues, ctx, refreshBody }));

    const summaryBits = [
      issues.length ? textOps.count(issues.length, 'issue') : null,
      cur.patch ? '+' + cur.patch.plus + ' −' + cur.patch.minus : null,
      cur.priority,
    ].filter(Boolean).join(', ');
    pad.append(
      domOps.el(
        'div',
        'reader-head',
        domOps.el('h1', 'heading', cur.displayPath),
        domOps.el('div', 'mono reader-path', cur.path + (summaryBits ? '  (' + summaryBits + ')' : '')),
      ),
    );

    if (cur.patch) {
      const patchHead = domOps.el(
        'div',
        'fr',
        domOps.el('span', 'fr-label-fix nowrap', 'Verified patch'),
        domOps.el('span', 'sub wide cut fr-title', cur.patch.why),
        domOps.el('span', 'mono push fr-stats', domOps.el('span', 'plus', '+' + cur.patch.plus), ' ', domOps.el('span', 'minus', '−' + cur.patch.minus)),
      );
      const grid = domOps.el('div', state.splitDiff ? 'diff-grid diff-grid-split' : 'diff-grid');
      grid.append(state.splitDiff ? diffOps.renderSplit(cur.patch.parsedHunks) : diffOps.renderUnified(cur.patch.parsedHunks));
      pad.append(domOps.el('section', 'panel', patchHead, grid));
    }

    if (issues.length) {
      if (cur.patch) pad.append(domOps.el('h2', 'subhead', 'Issues in this file (' + issues.length + ')'));
      const stack = domOps.el('div', 'pad-stack');
      for (const f of issues) stack.append(issueOps.buildIssuePanel(f, cur.patch, ctx, refreshBody));
      pad.append(stack);
    }
    reader.append(pad);
    return reader;
  },
  renderBody(panes, ctx) {
    const { model, state, ui } = ctx;
    const files = modelOps.filteredFiles(model, state);
    const first = files[0];
    if (first && !files.some(fg => fg.path === state.selectedPath)) {
      state.selectedPath = first.path;
    }
    const refresh = () => standaloneOps.renderBody(panes, ctx);
    const side = standaloneOps.buildFileList(files, ctx, refresh);
    const reader = standaloneOps.buildFileReader(files, ctx, refresh);
    panes.replaceChildren(side, reader);
    side.scrollTop = ui.listScrollTop;
  },
  render(ctx) {
    const { app, model, state, ui, render } = ctx;
    const shell = domOps.el('div', 'shell ' + (state.phoneView === 'reader' ? 'v-reader' : 'v-list'));
    shell.append(standaloneOps.buildTopBar(ctx));

    const strip = domOps.el('div', 'tabs strip', ...domOps.buildFilterButtons(model, state, id => {
      state.filter = id;
      const first = modelOps.filteredFiles(model, state)[0];
      if (first) state.selectedPath = first.path;
      ui.listScrollTop = 0;
      render();
    }));
    strip.setAttribute('role', 'group');
    strip.setAttribute(ATTR_LABEL, 'Filter files');

    const search = domOps.el('input', 'find push');
    search.id = 'q-app';
    search.type = 'search';
    search.setAttribute(ATTR_LABEL, 'Search files');
    search.placeholder = 'Search';
    search.value = state.q;
    search.oninput = e => {
      state.q = e.target.value;
      const panes = app.querySelector('.panes');
      if (panes) standaloneOps.renderBody(panes, ctx);
    };
    ui.searchInput = search;
    strip.append(search);
    shell.append(strip);

    const panes = domOps.el('div', 'panes');
    shell.append(panes);
    app.replaceChildren(shell);
    standaloneOps.renderBody(panes, ctx);
  },
};
