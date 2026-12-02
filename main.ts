// Nonogram solver — written from scratch for make.fun
// nonogram-solver-01-run-20261202.
//
// Strategy: exact line solving by dynamic programming (every placement of
// every line is considered, so each line is solved as far as its own clues
// allow), queue-based propagation across rows and columns, then an
// iterative depth-first search that branches on whole LINE placements:
// the line with the fewest feasible placements is picked and each of its
// placements is tried in turn. Branching on a line fills many cells at
// once, which collapses the search far faster than branching cell by cell.
// All budgets are counted in units of work (line solves / search steps),
// never in wall-clock time, so two executions of the same input produce
// byte-identical output.
//
// Input:  /input/<id>/puzzle.txt — "W H", then H row clue lines, then W
// column clue lines ("0" means no blocks).
// Output: /output/<id>/solution.txt — H lines of W '#' / '.' characters.
// Every instance always gets a well-formed answer file, even when the
// search budget runs out (unsolved cells fall back to '.').

import * as fs from "node:fs";
import * as path from "node:path";

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

// Work budgets (units of work, deterministic — never wall-clock time).
const TOTAL_LINE_SOLVES = 900000;
const PER_PUZZLE_STEPS = 5000;
const PLACEMENT_CAP = 48;

let lineSolves = 0;
let lineSolveLimit = TOTAL_LINE_SOLVES;

class BudgetOut extends Error {}

// ---------------------------------------------------------------------------
// Line DP
//
// prepareLine fills the scratch tables for one line and reports whether
// any placement exists at all:
//   pref[i][j] = the first i blocks fit inside cells [0..j) with every
//     known-filled cell there covered;
//   suff[i][j] = blocks i.. fit inside cells [j..n) with every
//     known-filled cell there covered.
// A cell can be filled iff some block has a feasible start covering it;
// it can be empty iff some split of the blocks leaves it empty.
// ---------------------------------------------------------------------------

const scratch = {
  pref: new Uint8Array(0),
  suff: new Uint8Array(0),
  emptyPref: new Int32Array(0),
  filledPref: new Int32Array(0),
  diff: new Int32Array(0),
};

function ensureScratch(m: number, n: number): void {
  const need = (m + 1) * (n + 1);
  if (scratch.pref.length < need) {
    scratch.pref = new Uint8Array(need);
    scratch.suff = new Uint8Array(need);
  }
  if (scratch.emptyPref.length < n + 1) {
    scratch.emptyPref = new Int32Array(n + 1);
    scratch.filledPref = new Int32Array(n + 1);
  }
  if (scratch.diff.length < n + 1) {
    scratch.diff = new Int32Array(n + 1);
  }
}

function prepareLine(cells: Int8Array, clue: number[]): boolean {
  const n = cells.length;
  const m = clue.length;
  ensureScratch(m, n);
  const W = n + 1;
  const pref = scratch.pref;
  const suff = scratch.suff;
  const emptyPref = scratch.emptyPref;
  const filledPref = scratch.filledPref;

  emptyPref[0] = 0;
  filledPref[0] = 0;
  for (let j = 0; j < n; j++) {
    emptyPref[j + 1] = emptyPref[j] + (cells[j] === EMPTY ? 1 : 0);
    filledPref[j + 1] = filledPref[j] + (cells[j] === FILLED ? 1 : 0);
  }
  const blockFits = (s: number, b: number): boolean =>
    emptyPref[s + b] - emptyPref[s] === 0;

  pref[0] = 1;
  for (let j = 1; j <= n; j++) pref[j] = filledPref[j] === 0 ? 1 : 0;
  for (let i = 1; i <= m; i++) {
    pref[i * W] = 0;
    const b = clue[i - 1];
    for (let j = 1; j <= n; j++) {
      let v = 0;
      if (cells[j - 1] !== FILLED && pref[i * W + j - 1]) {
        v = 1; // leave cell j-1 empty
      } else if (j >= b && blockFits(j - b, b)) {
        const s = j - b;
        if (s === 0) {
          if (i === 1) v = 1;
        } else if (cells[s - 1] !== FILLED && pref[(i - 1) * W + s - 1]) {
          v = 1; // block i-1 ends at j, separator at s-1 empty
        }
      }
      pref[i * W + j] = v;
    }
  }
  if (!pref[m * W + n]) return false;

  suff[m * W + n] = 1;
  for (let j = n - 1; j >= 0; j--) {
    suff[m * W + j] =
      cells[j] !== FILLED && suff[m * W + j + 1] ? 1 : 0;
  }
  for (let i = m - 1; i >= 0; i--) {
    suff[i * W + n] = 0;
    const b = clue[i];
    for (let j = n - 1; j >= 0; j--) {
      let v = 0;
      if (cells[j] !== FILLED && suff[i * W + j + 1]) {
        v = 1; // leave cell j empty
      } else if (j + b <= n && blockFits(j, b)) {
        const e = j + b;
        if (e === n) {
          if (i === m - 1) v = 1;
        } else if (cells[e] !== FILLED && suff[(i + 1) * W + e + 1]) {
          v = 1; // block i at j, separator at e empty
        }
      }
      suff[i * W + j] = v;
    }
  }
  return true;
}

// Feasible start positions of every block, from the tables prepareLine
// just built. A start s of block i is feasible when the blocks before it
// fit before s (with an empty separator), the block's cells hold no known
// empty cell, and the blocks after it fit after s (with an empty
// separator).
function feasibleStarts(cells: Int8Array, clue: number[]): number[][] {
  const n = cells.length;
  const m = clue.length;
  const W = n + 1;
  const pref = scratch.pref;
  const suff = scratch.suff;
  const emptyPref = scratch.emptyPref;
  const out: number[][] = [];
  for (let i = 0; i < m; i++) {
    const b = clue[i];
    const list: number[] = [];
    for (let s = 0; s + b <= n; s++) {
      if (emptyPref[s + b] - emptyPref[s] !== 0) continue;
      let ok: boolean;
      if (s === 0) ok = i === 0;
      else ok = cells[s - 1] !== FILLED && !!pref[i * W + s - 1];
      if (!ok) continue;
      const e = s + b;
      if (e === n) ok = i === m - 1;
      else ok = cells[e] !== FILLED && !!suff[(i + 1) * W + e + 1];
      if (ok) list.push(s);
    }
    out.push(list);
  }
  return out;
}

// All placements of a line (each placement = its blocks' start positions),
// or null when there are more than `cap`. Placements respect the known
// cells; gaps between blocks must hold no known-filled cell.
function enumeratePlacements(
  cells: Int8Array,
  clue: number[],
  cap: number,
): number[][] | null {
  const n = cells.length;
  const m = clue.length;
  if (!prepareLine(cells, clue)) return [];
  const starts = feasibleStarts(cells, clue);
  const filledPref = scratch.filledPref;
  const found: number[][] = [];
  const cur: number[] = new Array(m);
  const rec = (i: number, lo: number): void => {
    if (found.length > cap) return;
    if (i === m) {
      // No known-filled cell may sit after the last block. (lo can be
      // n+1 when the last block ends exactly at the line's end.)
      if (filledPref[n] - filledPref[Math.min(lo, n)] === 0) {
        found.push(cur.slice());
      }
      return;
    }
    for (const s of starts[i]) {
      if (s < lo) continue;
      if (filledPref[s] - filledPref[lo] !== 0) continue;
      cur[i] = s;
      rec(i + 1, s + clue[i] + 1);
      if (found.length > cap) return;
    }
  };
  rec(0, 0);
  if (found.length > cap) return null;
  return found;
}

// Apply one line's clues to `cells` in place.
// Returns -1 on contradiction, 0 when nothing changed, 1 when cells
// changed; `changed` holds the indices that changed.
function solveLine(
  cells: Int8Array,
  clue: number[],
  changed: number[],
): number {
  const n = cells.length;
  const m = clue.length;
  // Fast path: a fully known line is checked directly, no DP needed.
  let unknowns = 0;
  for (let j = 0; j < n; j++) if (cells[j] === UNKNOWN) unknowns++;
  if (unknowns === 0) {
    const got: number[] = [];
    let run = 0;
    for (let j = 0; j < n; j++) {
      if (cells[j] === FILLED) run++;
      else if (run > 0) {
        got.push(run);
        run = 0;
      }
    }
    if (run > 0) got.push(run);
    if (got.length !== m) return -1;
    for (let i = 0; i < m; i++) if (got[i] !== clue[i]) return -1;
    changed.length = 0;
    return 0;
  }
  if (!prepareLine(cells, clue)) return -1;
  const W = n + 1;
  const pref = scratch.pref;
  const suff = scratch.suff;

  // Which cells can be filled: diff over feasible block starts.
  const diff = scratch.diff;
  for (let j = 0; j <= n; j++) diff[j] = 0;
  const starts = feasibleStarts(cells, clue);
  for (let i = 0; i < m; i++) {
    const b = clue[i];
    for (const s of starts[i]) {
      diff[s]++;
      diff[s + b]--;
    }
  }

  let nChanged = 0;
  let running = 0;
  for (let p = 0; p < n; p++) {
    running += diff[p];
    const canFill = running > 0;
    // Can be empty: some split of the blocks leaves p empty.
    let canEmpty = false;
    if (cells[p] !== FILLED) {
      for (let i = 0; i <= m; i++) {
        if (pref[i * W + p] && suff[i * W + p + 1]) {
          canEmpty = true;
          break;
        }
      }
    }
    if (!canFill && !canEmpty) return -1;
    if (canFill && !canEmpty && cells[p] !== FILLED) {
      cells[p] = FILLED;
      changed[nChanged++] = p;
    } else if (!canFill && canEmpty && cells[p] !== EMPTY) {
      cells[p] = EMPTY;
      changed[nChanged++] = p;
    }
  }
  changed.length = nChanged;
  return nChanged > 0 ? 1 : 0;
}

// ---------------------------------------------------------------------------
// Puzzle
// ---------------------------------------------------------------------------

interface Puzzle {
  id: string;
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(id: string, text: string): Puzzle {
  const lines = text.trim().split("\n");
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l: string): number[] =>
    l.trim() === "0" ? [] : l.trim().split(/\s+/).map(Number);
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { id, width, height, rows, cols };
}

function gridToText(grid: Int8Array, p: Puzzle): string {
  const out: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let line = "";
    for (let x = 0; x < p.width; x++) {
      line += grid[y * p.width + x] === FILLED ? "#" : ".";
    }
    out.push(line);
  }
  return out.join("\n") + "\n";
}

// Read one line's current cells: rows are contiguous, columns are copied.
function readLine(grid: Int8Array, p: Puzzle, line: number, buf: Int8Array): Int8Array {
  if (line < p.height) {
    return new Int8Array(
      grid.buffer,
      grid.byteOffset + line * p.width,
      p.width,
    );
  }
  const x = line - p.height;
  for (let y = 0; y < p.height; y++) buf[y] = grid[y * p.width + x];
  return buf;
}

// Write a placement (block starts) into a line; returns the changed cell
// indices (flat grid indices).
function applyPlacement(
  grid: Int8Array,
  p: Puzzle,
  line: number,
  starts: number[],
): number[] {
  const clue = line < p.height ? p.rows[line] : p.cols[line - p.height];
  const n = line < p.height ? p.width : p.height;
  const values = new Int8Array(n).fill(EMPTY);
  for (let i = 0; i < clue.length; i++) {
    for (let k = 0; k < clue[i]; k++) values[starts[i] + k] = FILLED;
  }
  const changed: number[] = [];
  if (line < p.height) {
    const y = line;
    for (let x = 0; x < n; x++) {
      const idx = y * p.width + x;
      if (grid[idx] !== values[x]) {
        grid[idx] = values[x];
        changed.push(idx);
      }
    }
  } else {
    const x = line - p.height;
    for (let y = 0; y < n; y++) {
      const idx = y * p.width + x;
      if (grid[idx] !== values[y]) {
        grid[idx] = values[y];
        changed.push(idx);
      }
    }
  }
  return changed;
}

// ---------------------------------------------------------------------------
// Propagation with a dirty-line queue. Returns false on contradiction.
// `seeds` lists the lines that may have changed since the grid was last
// propagated to a fixpoint; null means "everything" (first call per
// puzzle). A search step only dirties the lines its branch touched, which
// makes each step far cheaper than a full re-propagation.
// ---------------------------------------------------------------------------

// Reused propagation scratch (propagate is never called re-entrantly,
// so one set of buffers serves every call and avoids per-call
// allocation in the hottest loop).
const propScratch = {
  dirty: new Uint8Array(0),
  queue: [] as number[],
  changed: [] as number[],
  colBuf: new Int8Array(0),
};

function propagate(
  grid: Int8Array,
  p: Puzzle,
  seeds: number[] | null,
  record: number[] | null = null,
): boolean {
  const W = p.width;
  const H = p.height;
  const total = H + W;
  if (propScratch.dirty.length < total) {
    propScratch.dirty = new Uint8Array(total);
  }
  if (propScratch.colBuf.length < H) {
    propScratch.colBuf = new Int8Array(H);
  }
  const dirty = propScratch.dirty;
  dirty.fill(0, 0, total);
  const queue = propScratch.queue;
  queue.length = 0;
  if (seeds === null) {
    for (let i = 0; i < total; i++) {
      dirty[i] = 1;
      queue.push(i);
    }
  } else {
    for (const i of seeds) {
      if (!dirty[i]) {
        dirty[i] = 1;
        queue.push(i);
      }
    }
  }
  let head = 0;
  const changed = propScratch.changed;
  const colBuf = propScratch.colBuf;
  while (head < queue.length) {
    const line = queue[head++];
    dirty[line] = 0;
    if (++lineSolves > lineSolveLimit) throw new BudgetOut();
    let res: number;
    if (line < H) {
      const row = new Int8Array(grid.buffer, grid.byteOffset + line * W, W);
      res = solveLine(row, p.rows[line], changed);
      if (res === -1) return false;
      if (res === 1) {
        for (const x of changed) {
          if (record !== null) record.push(line * W + x);
          const c = H + x;
          if (!dirty[c]) {
            dirty[c] = 1;
            queue.push(c);
          }
        }
      }
    } else {
      const x = line - H;
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      res = solveLine(colBuf, p.cols[x], changed);
      if (res === -1) return false;
      if (res === 1) {
        for (const y of changed) {
          grid[y * W + x] = colBuf[y];
          if (record !== null) record.push(y * W + x);
          if (!dirty[y]) {
            dirty[y] = 1;
            queue.push(y);
          }
        }
      }
    }
  }
  return true;
}

// The row or column with the fewest unknown cells (> 0). Returns null
// when the grid is full.
function shortestLine(
  grid: Int8Array,
  p: Puzzle,
): { line: number; count: number } | null {
  const W = p.width;
  const H = p.height;
  let best: { line: number; count: number } | null = null;
  for (let y = 0; y < H; y++) {
    let count = 0;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) count++;
    }
    if (count > 0 && (best === null || count < best.count)) {
      best = { line: y, count };
      if (count === 1) return best;
    }
  }
  for (let x = 0; x < W; x++) {
    let count = 0;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) count++;
    }
    if (count > 0 && (best === null || count < best.count)) {
      best = { line: H + x, count };
      if (count === 1) return best;
    }
  }
  return best;
}

// Probing budget: probing may use at most this many line solves within
// the current puzzle (set by solvePuzzle), so the search keeps its share.
let probeLineLimit = 0;

// Stamp array for probing's agreement check: marks the cells changed by
// the FILLED trial of the current cell, so the EMPTY trial's changed
// cells can be intersected without allocating a Set per probed cell.
let probeStamp = new Int32Array(0);
let probeToken = 0;

// One probing round over the current grid (which must already be
// propagated to a fixpoint). For every unknown cell, both values are
// tried with propagation. A value whose trial contradicts is impossible,
// so the cell is forced the other way; a cell forced to the same value
// in both trials is forced too. Returns -1 on contradiction (the grid
// has no solution), 0 when nothing was forced, else the number of cells
// forced. Forced cells are applied to `grid` but not propagated by this
// function; the caller re-propagates them. Stops the round early (and
// keeps what it found) when the probing budget runs out.
function probeRound(grid: Int8Array, p: Puzzle): number {
  const W = p.width;
  const H = p.height;
  const forced = new Map<number, number>();
  const cells: number[] = [];
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) cells.push(i);
  }
  const rec0: number[] = [];
  const rec1: number[] = [];
  for (const cell of cells) {
    if (lineSolves > probeLineLimit) break;
    const y = Math.floor(cell / W);
    const x = cell % W;
    const trials: (Int8Array | null)[] = [null, null];
    let stopped = false;
    for (let t = 0; t < 2; t++) {
      const v = t === 0 ? FILLED : EMPTY;
      const trial = grid.slice();
      trial[cell] = v;
      const rec = t === 0 ? rec0 : rec1;
      rec.length = 0;
      try {
        if (propagate(trial, p, [y, H + x], rec)) trials[t] = trial;
      } catch (e) {
        if (!(e instanceof BudgetOut)) throw e;
        stopped = true;
        break;
      }
    }
    if (stopped) break;
    if (trials[0] === null && trials[1] === null) return -1;
    if (trials[0] === null) {
      forced.set(cell, EMPTY);
    } else if (trials[1] === null) {
      forced.set(cell, FILLED);
    } else {
      // Cells forced identically in both trials are forced in reality.
      if (probeStamp.length < grid.length) {
        probeStamp = new Int32Array(grid.length);
      }
      probeToken++;
      for (const idx of rec0) probeStamp[idx] = probeToken;
      for (const idx of rec1) {
        if (
          probeStamp[idx] === probeToken &&
          grid[idx] === UNKNOWN &&
          trials[0][idx] === trials[1][idx]
        ) {
          forced.set(idx, trials[0][idx]);
        }
      }
    }
  }
  if (forced.size === 0) return 0;
  const seeds: number[] = [];
  for (const [cell, v] of forced) {
    grid[cell] = v;
    const row = Math.floor(cell / W);
    const col = H + (cell % W);
    if (!seeds.includes(row)) seeds.push(row);
    if (!seeds.includes(col)) seeds.push(col);
  }
  try {
    if (!propagate(grid, p, seeds)) return -1;
  } catch (e) {
    if (!(e instanceof BudgetOut)) throw e;
    // Budget ran out mid-repropagation: keep the forced cells; the
    // grid is no longer at a fixpoint, so probing stops here.
    return forced.size;
  }
  return forced.size;
}

// Probe to a fixpoint: repeat rounds until a round forces nothing (or
// contradicts, or the probing budget runs out). Big loose puzzles stall
// after a few rounds, so they get only a few.
function probeToFixpoint(grid: Int8Array, p: Puzzle): boolean {
  const maxRounds = p.width * p.height > 3000 ? 4 : 100;
  for (let round = 0; round < maxRounds; round++) {
    if (lineSolves > probeLineLimit) return true;
    let n: number;
    try {
      n = probeRound(grid, p);
    } catch (e) {
      if (!(e instanceof BudgetOut)) throw e;
      return true;
    }
    if (n === -1) return false;
    if (n === 0) return true;
  }
  return true;
}

// Pick the branching line: among the lines with the fewest unknown cells,
// the one with the fewest feasible placements (at least 2). Returns null
// when no tried line has few enough placements to branch on.
function chooseLineBranch(
  grid: Int8Array,
  p: Puzzle,
): { line: number; placements: number[][] } | null {
  const W = p.width;
  const H = p.height;
  const counts: { line: number; count: number }[] = [];
  for (let y = 0; y < H; y++) {
    let count = 0;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) count++;
    }
    if (count > 0) counts.push({ line: y, count });
  }
  for (let x = 0; x < W; x++) {
    let count = 0;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) count++;
    }
    if (count > 0) counts.push({ line: H + x, count });
  }
  counts.sort((a, b) => a.count - b.count);
  const buf = new Int8Array(Math.max(H, W));
  let best: { line: number; placements: number[][] } | null = null;
  for (let t = 0; t < Math.min(6, counts.length); t++) {
    const line = counts[t].line;
    const cells = readLine(grid, p, line, buf);
    const clue = line < H ? p.rows[line] : p.cols[line - H];
    const placements = enumeratePlacements(cells, clue, PLACEMENT_CAP);
    if (placements === null || placements.length < 2) continue;
    if (best === null || placements.length < best.placements.length) {
      best = { line, placements };
      if (placements.length === 2) break;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Iterative DFS over line placements (cell branching as a fallback).
// Explicit stack, no recursion, deterministic order. Each frame's snapshot
// is the pristine grid before its branch, so backtracking restores
// exactly.
// ---------------------------------------------------------------------------

type Frame =
  | { kind: "cell"; snap: Int8Array | null; cell: number }
  | {
      kind: "line";
      snap: Int8Array;
      line: number;
      placements: number[][];
      idx: number;
    };

function backtrack(
  stack: Frame[],
  grid: Int8Array,
  p: Puzzle,
): { grid: Int8Array; seeds: number[] } | null {
  while (stack.length > 0) {
    const f = stack.pop() as Frame;
    if (f.kind === "cell") {
      if (f.snap !== null) {
        // An EMPTY branch needs no snapshot: it is never restored from.
        grid = f.snap;
        grid[f.cell] = EMPTY;
        stack.push({ kind: "cell", snap: null, cell: f.cell });
        return {
          grid,
          seeds: [
            Math.floor(f.cell / p.width),
            p.height + (f.cell % p.width),
          ],
        };
      }
      // EMPTY already failed too: discard the frame.
    } else {
      if (f.idx + 1 < f.placements.length) {
        const snapCopy = f.snap.slice();
        grid = f.snap;
        const changed = applyPlacement(
          grid,
          p,
          f.line,
          f.placements[f.idx + 1],
        );
        stack.push({
          kind: "line",
          snap: snapCopy,
          line: f.line,
          placements: f.placements,
          idx: f.idx + 1,
        });
        const seeds = [f.line];
        for (const idx of changed) {
          const col = p.height + (idx % p.width);
          if (!seeds.includes(col)) seeds.push(col);
          const row = Math.floor(idx / p.width);
          if (!seeds.includes(row)) seeds.push(row);
        }
        return { grid, seeds };
      }
      // No placements left: discard the frame.
    }
  }
  return null;
}

function search(grid: Int8Array, p: Puzzle, stepLimit: number): Int8Array | null {
  const stack: Frame[] = [];
  let steps = 0;
  let seeds: number[] = [];
  while (true) {
    if (++steps > stepLimit) throw new BudgetOut();
    if (!propagate(grid, p, seeds)) {
      const bt = backtrack(stack, grid, p);
      if (bt === null) return null;
      grid = bt.grid;
      seeds = bt.seeds;
      continue;
    }
    seeds = [];
    const branch = chooseLineBranch(grid, p);
    if (branch !== null) {
      stack.push({
        kind: "line",
        snap: grid.slice(),
        line: branch.line,
        placements: branch.placements,
        idx: 0,
      });
      const changed = applyPlacement(
        grid,
        p,
        branch.line,
        branch.placements[0],
      );
      seeds = [branch.line];
      for (const idx of changed) {
        const col = p.height + (idx % p.width);
        if (!seeds.includes(col)) seeds.push(col);
        const row = Math.floor(idx / p.width);
        if (!seeds.includes(row)) seeds.push(row);
      }
      continue;
    }
    // Fallback: branch on a single cell of the most constrained line.
    const target = shortestLine(grid, p);
    if (target === null) return grid; // solved
    let cell = -1;
    if (target.line < p.height) {
      const y = target.line;
      for (let x = 0; x < p.width; x++) {
        if (grid[y * p.width + x] === UNKNOWN) {
          cell = y * p.width + x;
          break;
        }
      }
    } else {
      const x = target.line - p.height;
      for (let y = 0; y < p.height; y++) {
        if (grid[y * p.width + x] === UNKNOWN) {
          cell = y * p.width + x;
          break;
        }
      }
    }
    stack.push({ kind: "cell", snap: grid.slice(), cell });
    grid[cell] = FILLED;
    seeds = [
      Math.floor(cell / p.width),
      p.height + (cell % p.width),
    ];
  }
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

// Per-puzzle line-solve budget by size class. Small puzzles need almost
// nothing; mid-size ones need a big probing budget; big ones cannot be
// won in the time available, so they get only a token budget and must
// not starve the mid ones. Set by the driver before each puzzle.
let puzzleClassCap = 0;

function classCapFor(p: Puzzle): number {
  const area = p.width * p.height;
  if (area <= 1000) return 30000;
  if (area <= 2500) return 300000;
  return 60000;
}

function solvePuzzle(p: Puzzle, steps: number): Int8Array {
  const grid = new Int8Array(p.width * p.height); // all UNKNOWN
  let propagated = false;
  try {
    propagated = propagate(grid, p, null);
  } catch (e) {
    if (!(e instanceof BudgetOut)) throw e;
    return grid.slice();
  }
  if (!propagated) return grid.slice();
  // Probing first: it collapses loose random puzzles far more cheaply
  // than branching. It may use up to 90% of this puzzle's class budget;
  // the search after probing needs very little when probing worked, and
  // is hopeless anyway when it did not.
  probeLineLimit = lineSolves + Math.floor(puzzleClassCap * 0.9);
  let probeOk = true;
  try {
    probeOk = probeToFixpoint(grid, p);
  } catch (e) {
    if (!(e instanceof BudgetOut)) throw e;
  }
  const fallback = grid.slice();
  if (!probeOk) return fallback;
  // A puzzle left with many unknowns after probing is not going to fall
  // to a short search; give it only a token attempt and save the budget
  // (and the wall clock) for the puzzles that can still be won.
  let unk = 0;
  for (const v of grid) if (v === UNKNOWN) unk++;
  const puzzleSteps = unk > 500 ? 200 : steps;
  try {
    const solved = search(grid, p, puzzleSteps);
    if (solved !== null) return solved;
  } catch (e) {
    if (!(e instanceof BudgetOut)) throw e;
  }
  return fallback;
}

function main(): void {
  const inputDir = fs.existsSync("/input") ? "/input" : "input";
  const outputDir = fs.existsSync("/output") ? "/output" : "output";
  const ids = fs
    .readdirSync(inputDir, { withFileTypes: true })
    .filter((d) => d.isDirectory())
    .map((d) => d.name)
    .sort();
  const puzzles: Puzzle[] = [];
  for (const id of ids) {
    const text = fs.readFileSync(path.join(inputDir, id, "puzzle.txt"), "utf8");
    puzzles.push(parsePuzzle(id, text));
  }
  // Smallest first: cheap puzzles bank work for the big ones. Each
  // puzzle gets its size-class budget, bounded by the global cap.
  puzzles.sort((a, b) => a.width * a.height - b.width * b.height);
  for (const p of puzzles) {
    puzzleClassCap = classCapFor(p);
    lineSolveLimit = Math.min(
      lineSolves + puzzleClassCap,
      TOTAL_LINE_SOLVES,
    );
    const grid = solvePuzzle(p, PER_PUZZLE_STEPS);
    const dir = path.join(outputDir, p.id);
    fs.mkdirSync(dir, { recursive: true });
    fs.writeFileSync(path.join(dir, "solution.txt"), gridToText(grid, p));
  }
}

main();
