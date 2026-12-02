[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/sontv01034/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/sontv01034/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver

A nonogram solver written from scratch for the
[make.fun nonogram-solver-01-run-20261202 bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202).
One program, `main.ts` (Node 22, no dependencies), answers all 10 instances
of a set in a single run: it reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` for each.

## How it works

1. **Exact line solving.** Each row and column is solved by dynamic
   programming over all of its placements: a cell is fixed only when every
   placement consistent with the clues agrees on it. The DP tables are
   verified against brute-force enumeration on thousands of random lines.
2. **Propagation.** Solved cells dirty their crossing lines, which are
   re-solved through a queue until a fixpoint.
3. **Probing.** For every unknown cell, both values are tried with
   propagation. A value whose trial contradicts is impossible; a cell
   forced to the same value in both trials is forced. Rounds repeat to a
   fixpoint — on loose random puzzles this collapses most of the grid
   where line solving alone fixes almost nothing.
4. **Search.** If cells remain, an iterative depth-first search branches
   on whole line placements (the line with the fewest feasible placements
   first), falling back to single-cell branching. The stack is explicit,
   so there is no recursion-depth limit.

All budgets are counted in units of work (line solves / search steps),
never in wall-clock time, so two executions of the same input produce
byte-identical output. Every instance always gets a well-formed answer
file, even when the search budget runs out.

## Practice-set result

On the kit's practice set the solver answers 6 of 10 instances (all four
small ones, both mid-size ones) in about 10 seconds on one CPU. The four
60–70-cell instances are random grids at ~51% density whose lines each
have over 170,000 feasible placements; probing stalls on them and they
are left with a token search so they cannot eat the wall-clock budget.

## Layout

- `main.ts` — the whole solver (entrypoint, run as `node main.ts`)
- `LICENSE` — MIT
