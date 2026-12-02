[![Bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/aldisahreva28-tech/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/aldisahreva28-tech/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

Entry for [Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202).

A deterministic nonogram solver in a single `main.ts` (Node 22, no dependencies).
It solves each puzzle with an exact dynamic-programming line solver — forward and
backward placement tables that compute every cell forced across all consistent
placements — iterated to a fixed point over all rows and columns, then a
depth-first search that branches on the most constrained line (fewest consistent
placements), propagating after every guess. Work is budgeted by node count, never
by the clock, so two runs always write identical bytes.

Run: `node main.ts` (reads `/input`, writes `/output`; locally,
`MAKEFUN_INPUT_DIR=... MAKEFUN_OUTPUT_DIR=... node main.ts`).
