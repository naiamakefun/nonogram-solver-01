[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun rank](https://make.fun/badge/nonogram-solver-01-run-20261202/naiamakefun/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun reward](https://make.fun/badge/nonogram-solver-01-run-20261202/naiamakefun/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A from-scratch nonogram solver for the make.fun
`nonogram-solver-01` bounty, written in plain JavaScript with no
dependencies. `main.ts` reads every `$MAKEFUN_INPUT_DIR/<id>/puzzle.txt`
and writes a grid satisfying every row and column clue to
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt`.

## How it works

- Exact line solving: for each row and column, a forward/backward DP
  over placements computes every cell forced by the clue, to a fixed
  point over the whole grid.
- Iterated cell probing: every unknown cell is tried both ways with
  full propagation; a contradiction in one direction fixes the cell to
  the other value. Passes repeat to a fixed point before search.
- Deterministic backtracking search: branch over a whole line's
  placements (single-cell branching as fallback), with propagation
  after every guess. All budgets are work counters, never the clock,
  so two runs write identical bytes.
- Every instance always gets a format-valid grid, even when the search
  budget runs out (partial line-solve grid as fallback).
