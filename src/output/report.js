'use strict';

import { FILTER_PATCH, compactOps, modelOps } from './report-model.js';
import { detectDarkHost, inlineOps, standaloneOps } from './report-render.js';

const HASH_FINDING_RE = /^#f-(\d+)$/;
const NAV_KEYS = { j: 1, ArrowDown: 1, k: -1, ArrowUp: -1 };

function stepFileSelection(delta, ctx) {
  const { model, state, ui } = ctx;
  const files = modelOps.filteredFiles(model, state);
  const idx = files.findIndex(fg => fg.path === state.selectedPath);
  const target = idx >= 0 ? files[idx + delta] : undefined;
  if (!target) return false;
  state.selectedPath = target.path;
  const panes = ui.app.querySelector('.panes');
  if (panes) standaloneOps.renderBody(panes, ctx);
  return true;
}

function handleKeydown(e, ctx) {
  const { state, ui, render } = ctx;
  const active = document.activeElement;
  if (active?.tagName === 'INPUT' || active?.tagName === 'TEXTAREA') {
    if (e.key !== 'Escape') return;
    if (state.q) { state.q = ''; render(); }
    active.blur();
    return;
  }
  if (e.key === '/' && ui.searchInput) {
    e.preventDefault();
    ui.searchInput.focus();
    return;
  }
  if (e.key === 'Escape' && state.phoneView === 'reader') {
    state.phoneView = 'list';
    render();
    return;
  }
  const delta = NAV_KEYS[e.key] ?? 0;
  if (delta && stepFileSelection(delta, ctx)) e.preventDefault();
}

function applyLocationHash(model, state) {
  const h = location.hash;
  if (h === '#patch' && model.patchFiles.length) {
    state.filter = FILTER_PATCH;
    return;
  }
  const m = h.match(HASH_FINDING_RE);
  if (!m) return;
  const rawIdx = Number(m[1]);
  const found = model.visible.find(f => f.index === (model.aliases.get(rawIdx) ?? rawIdx));
  if (!found) return;
  state.filter = '';
  state.selectedPath = found.path;
  state.inlineOpenPath = found.path;
  state.inlineTab = 'issues';
  state.phoneView = 'reader';
}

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
  const firstFile = model.fileGroups[0];
  const state = {
    theme: detectDarkHost() ? 'dark' : 'light',
    filter: model.patchFiles.length ? FILTER_PATCH : '',
    q: '',
    selectedPath: firstFile?.path ?? null,
    phoneView: 'list',
    showAllFiles: false,
    offFiles: new Set(),
    splitDiff: false,
    copiedKey: null,
    inlineOpenPath: firstFile?.path ?? null,
    inlineTab: firstFile?.patch ? 'patch' : 'issues',
    inlineAll: false,
  };
  const ui = { app, searchInput: null, listScrollTop: 0 };
  const applyTheme = () => {
    app.style.colorScheme = state.theme;
    document.documentElement.style.colorScheme = state.theme;
  };
  const ctx = { app, model, state, ui, applyTheme, render: () => {} };
  ctx.render = () => (embedded ? inlineOps.render(ctx) : standaloneOps.render(ctx));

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
