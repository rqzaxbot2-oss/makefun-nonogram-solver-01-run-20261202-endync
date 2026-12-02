import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const UNK = 0, FIL = 1, EMP = 2;
const GLOBAL_END = Date.now() + Number(process.env.NG_BUDGET_MS ?? 50000);
let DEADLINE = GLOBAL_END;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const s = lines[0].trim().split(/\s+/).map(Number);
  const w = s[0], h = s[1];
  const clue = (l) => {
    const t = l.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  return { w, h, rows: lines.slice(1, 1 + h).map(clue), cols: lines.slice(1 + h, 1 + h + w).map(clue) };
}

const MAXW = 128;
const pe = new Int32Array(MAXW + 1);
const pf = new Int32Array(MAXW + 1);
const FA = new Uint8Array((MAXW + 1) * (MAXW + 1));
const BA = new Uint8Array((MAXW + 1) * (MAXW + 1));
const ce = new Uint8Array(MAXW);
const cf = new Uint8Array(MAXW);

function solveLine(cells, n, block) {
  const k = block.length;
  let total = k - 1;
  for (let i = 0; i < k; i++) total += block[i];
  if (total > n) return -1;

  pe[0] = 0; pf[0] = 0;
  for (let j = 0; j < n; j++) {
    pe[j + 1] = pe[j] + (cells[j] === EMP ? 1 : 0);
    pf[j + 1] = pf[j] + (cells[j] === FIL ? 1 : 0);
  }

  const W = n + 1;
  FA.fill(0, 0, (k + 1) * W);
  BA.fill(0, 0, (k + 1) * W);
  FA[0] = 1;
  for (let i = 0; i <= k; i++) {
    const row = i * W;
    for (let j = 0; j <= n; j++) {
      if (!FA[row + j]) continue;
      if (j < n && cells[j] !== FIL) FA[row + j + 1] = 1;
      if (i < k) {
        const L = block[i];
        if (j + L <= n && pe[j + L] - pe[j] === 0) {
          if (i + 1 === k) {
            FA[(k) * W + j + L] = 1;
          } else if (j + L < n && cells[j + L] !== FIL) {
            FA[(i + 1) * W + j + L + 1] = 1;
          }
        }
      }
    }
  }

  BA[k * W + n] = 1;
  for (let j = n - 1; j >= 0; j--) BA[k * W + j] = cells[j] === FIL ? 0 : BA[k * W + j + 1];
  for (let i = k - 1; i >= 0; i--) {
    const row = i * W, nxt = (i + 1) * W;
    const L = block[i];
    for (let j = n; j >= 0; j--) {
      let ok = 0;
      if (j < n && cells[j] !== FIL && BA[row + j + 1]) ok = 1;
      if (!ok && j + L <= n && pe[j + L] - pe[j] === 0) {
        if (i + 1 === k) {
          if (BA[k * W + j + L]) ok = 1;
        } else if (j + L < n && cells[j + L] !== FIL && BA[nxt + j + L + 1]) ok = 1;
      }
      BA[row + j] = ok;
    }
  }
  if (!BA[0]) return -1;

  ce.fill(0, 0, n);
  cf.fill(0, 0, n);
  for (let i = 0; i <= k; i++) {
    const row = i * W;
    for (let j = 0; j < n; j++) {
      if (FA[row + j] && cells[j] !== FIL && BA[row + j + 1]) ce[j] = 1;
    }
  }
  for (let i = 0; i < k; i++) {
    const L = block[i], row = i * W;
    for (let j = 0; j + L <= n; j++) {
      if (!FA[row + j]) continue;
      if (pe[j + L] - pe[j] !== 0) continue;
      let suffix = 0;
      if (i + 1 === k) suffix = BA[k * W + j + L];
      else if (j + L < n && cells[j + L] !== FIL && BA[(i + 1) * W + j + L + 1]) {
        suffix = 1;
        ce[j + L] = 1;
      }
      if (!suffix) continue;
      for (let t = 0; t < L; t++) cf[j + t] = 1;
    }
  }

  let changed = 0;
  for (let j = 0; j < n; j++) {
    const v = !ce[j] ? FIL : !cf[j] ? EMP : cells[j];
    if (v !== cells[j]) { cells[j] = v; changed = 1; }
  }
  return changed;
}

function lineConfigs(cells, n, block, cap) {
  const k = block.length;
  let total = k - 1;
  for (let i = 0; i < k; i++) total += block[i];
  if (total > n) return null;
  pe[0] = 0; pf[0] = 0;
  for (let j = 0; j < n; j++) {
    pe[j + 1] = pe[j] + (cells[j] === EMP ? 1 : 0);
    pf[j + 1] = pf[j] + (cells[j] === FIL ? 1 : 0);
  }
  const out = [];
  const cur = new Uint8Array(n);
  const rec = (i, gapFrom) => {
    if (out.length >= cap) return;
    if (i === k) {
      if (pf[n] - pf[gapFrom] !== 0) return;
      const c = cur.slice();
      for (let j = 0; j < n; j++) c[j] = c[j] === FIL ? FIL : EMP;
      out.push(c);
      return;
    }
    const L = block[i];
    for (let s = gapFrom; s + L <= n; s++) {
      if (pf[s] - pf[gapFrom] > 0) break;
      if (pe[s + L] - pe[s] !== 0) continue;
      if (i + 1 === k) { if (pf[n] - pf[s + L] !== 0) continue; }
      else { if (s + L >= n || cells[s + L] === FIL) continue; }
      for (let t = 0; t < L; t++) cur[s + t] = FIL;
      rec(i + 1, i + 1 === k ? s + L : s + L + 1);
      for (let t = 0; t < L; t++) cur[s + t] = UNK;
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

function solve(p) {
  const { w, h, rows, cols } = p;
  const grid = new Uint8Array(w * h);
  const buf = new Uint8Array(MAXW);
  const qR = new Int32Array(h + w + 8);
  const qC = new Int32Array(h + w + 8);
  let hR = 0, hC = 0;
  const inR = new Uint8Array(h);
  const inC = new Uint8Array(w);

  const reset = (r, c) => {
    hR = 0; hC = 0;
    inR.fill(0); inC.fill(0);
    inR[r] = 1; qR[hR++] = r;
    inC[c] = 1; qC[hC++] = c;
  };
  const tR = (r) => { if (!inR[r]) { inR[r] = 1; qR[hR++] = r; } };
  const tC = (c) => { if (!inC[c]) { inC[c] = 1; qC[hC++] = c; } };

  for (let r = 0; r < h; r++) { inR[r] = 1; qR[hR++] = r; }
  for (let c = 0; c < w; c++) { inC[c] = 1; qC[hC++] = c; }

  const propagate = () => {
    while (hR > 0 || hC > 0) {
      if (hR > 0) {
        const r = qR[--hR];
        inR[r] = 0;
        const base = r * w;
        for (let c = 0; c < w; c++) buf[c] = grid[base + c];
        if (solveLine(buf, w, rows[r]) < 0) return 0;
        for (let c = 0; c < w; c++) {
          if (buf[c] !== grid[base + c]) { grid[base + c] = buf[c]; tC(c); }
        }
      } else {
        const c = qC[--hC];
        inC[c] = 0;
        for (let r = 0; r < h; r++) buf[r] = grid[r * w + c];
        if (solveLine(buf, h, cols[c]) < 0) return 0;
        for (let r = 0; r < h; r++) {
          if (buf[r] !== grid[r * w + c]) { grid[r * w + c] = buf[r]; tR(r); }
        }
      }
    }
    return 1;
  };

  if (!propagate()) return null;

  const setQueue = (kind, idx) => {
    hR = 0; hC = 0; inR.fill(0); inC.fill(0);
    if (kind === 1) {
      inR[idx] = 1; qR[hR++] = idx;
      for (let c = 0; c < w; c++) { inC[c] = 1; qC[hC++] = c; }
    } else {
      inC[idx] = 1; qC[hC++] = idx;
      for (let r = 0; r < h; r++) { inR[r] = 1; qR[hR++] = r; }
    }
  };

  const CAP = 8;
  let nodes = 0;
  const applyLine = (kind, idx, cf) => {
    if (kind === 1) { const base = idx * w; for (let c = 0; c < w; c++) grid[base + c] = cf[c]; }
    else { for (let r = 0; r < h; r++) grid[r * w + idx] = cf[r]; }
    setQueue(kind, idx);
  };
  const search = () => {
    if ((++nodes & 15) === 0 && Date.now() > DEADLINE) return false;
    let anyUnk = false;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) { anyUnk = true; break; }
    if (!anyUnk) return true;

    let kind = 0, idx = -1, full = 9, cfgFull = null;
    for (let r = 0; r < h; r++) {
      const base = r * w;
      let unk = 0;
      for (let c = 0; c < w; c++) if (grid[base + c] === UNK) unk++;
      if (unk === 0) continue;
      if (Date.now() > DEADLINE) return false;
      for (let c = 0; c < w; c++) buf[c] = grid[base + c];
      const got = lineConfigs(buf, w, rows[r], CAP);
      if (!got || got.length === 0) return false;
      if (got.length === 1) {
        applyLine(1, r, got[0]);
        if (!propagate()) return false;
        return search();
      }
      if (got.length < CAP && got.length < full) { full = got.length; kind = 1; idx = r; cfgFull = got; if (full <= 2) break; }
    }
    if (!cfgFull) for (let c = 0; c < w; c++) {
      let unk = 0;
      for (let r = 0; r < h; r++) if (grid[r * w + c] === UNK) unk++;
      if (unk === 0) continue;
      if (Date.now() > DEADLINE) return false;
      for (let r = 0; r < h; r++) buf[r] = grid[r * w + c];
      const got = lineConfigs(buf, h, cols[c], CAP);
      if (!got || got.length === 0) return false;
      if (got.length === 1) {
        applyLine(2, c, got[0]);
        if (!propagate()) return false;
        return search();
      }
      if (got.length < CAP && got.length < full) { full = got.length; kind = 2; idx = c; cfgFull = got; }
    }

    const saved = grid.slice();
    if (cfgFull) {
      for (const cf of cfgFull) {
        applyLine(kind, idx, cf);
        if (propagate() && search()) return true;
        grid.set(saved);
      }
      return false;
    }

    let cell = -1;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) { cell = i; break; }
    if (cell < 0) return true;
    const r0 = (cell / w) | 0, c0 = cell % w;
    for (const v of [FIL, EMP]) {
      grid[cell] = v;
      setQueue(1, r0);
      if (propagate() && search()) return true;
      grid.set(saved);
    }
    return false;
  };

  search();
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) grid[i] = EMP;
  return grid;
}

function clash(p, grid) {
  const { w, h, rows, cols } = p;
  const clueOf = (arr) => {
    const out = []; let run = 0;
    for (const v of arr) { if (v) run++; else if (run) { out.push(run); run = 0; } }
    if (run) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let r = 0; r < h; r++) {
    const line = [];
    for (let c = 0; c < w; c++) line.push(grid[r * w + c] === FIL);
    if (!same(clueOf(line), rows[r])) return true;
  }
  for (let c = 0; c < w; c++) {
    const line = [];
    for (let r = 0; r < h; r++) line.push(grid[r * w + c] === FIL);
    if (!same(clueOf(line), cols[c])) return true;
  }
  return false;
}

export { parsePuzzle, solveLine, lineConfigs, solve, clash };

if (!process.env.NG_LIB) {
let ok = 0, bad = 0;
let pending = readdirSync(I).length;
const t0 = Date.now();
for (const id of readdirSync(I).sort()) {
  let text;
  try { text = readFileSync(`${I}/${id}/puzzle.txt`, 'utf8'); } catch { continue; }
  const p = parsePuzzle(text);
  const t1 = Date.now();
  const left = Math.max(1200, GLOBAL_END - Date.now());
  const share = Math.max(1200, Math.floor(left / Math.max(1, pending)));
  DEADLINE = Date.now() + Math.min(share, 12000);
  pending--;
  const grid = solve(p);
  let lines;
  if (grid) {
    lines = [];
    for (let r = 0; r < p.h; r++) {
      let s = '';
      for (let c = 0; c < p.w; c++) s += grid[r * p.w + c] === FIL ? '#' : '.';
      lines.push(s);
    }
  } else {
    lines = Array.from({ length: p.h }, () => '.'.repeat(p.w));
  }
  mkdirSync(`${O}/${id}`, { recursive: true });
  writeFileSync(`${O}/${id}/solution.txt`, lines.join('\n') + '\n');
  const good = grid && !clash(p, grid);
  if (good) ok++; else bad++;
  process.stderr.write(`${id} ${p.w}x${p.h} ${good ? 'OK' : 'FAIL'} ${Date.now() - t1}ms grid=${grid ? 'yes' : 'null'} filled=${grid ? grid.reduce((n, v) => n + (v === FIL ? 1 : 0), 0) : 0}\n`);
}
process.stderr.write(`solved ${ok}/${ok + bad} in ${Date.now() - t0}ms\n`);
}
