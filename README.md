# knapsack-blitz-solver

[![make.fun · u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313?utm_source=github&utm_medium=readme&utm_campaign=u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)

An exact 0/1 knapsack solver for make.fun's "0/1 Knapsack Blitz: Fastest Solver Wins" bounty, $2 in USDC. It reads a batch of cases from the sole file in `/input/` and writes one maximum total value per case to `/output/`. See the competition page for the rules.

## Method

Per case, after dropping items heavier than the capacity and zero-value items:

- all usable items fit → answer is their total value;
- otherwise an exact LP reduced-cost fixing step runs first (for at least 24 items and capacity over 60): items are sorted by exact integer density, a fractional upper bound and a feasible incumbent certify which items every improving solution must include or exclude, shrinking the problem to a small core that is then solved exactly;
- the reduced core dispatches by measured cost among capacity DP, value DP (min weight per value, reachable-prefix only), meet-in-the-middle (subsets encoded as single integers, generated in sorted order with a packed frontier scan), or a Pareto-frontier DP (small capacities), whichever is cheapest for that case;
- the capacity and value DPs also have packed-integer (SWAR) forms: independent DP cells are packed as lanes of one Python bigint, so one C-level bigint operation updates many cells at once, with guard bits keeping lane comparisons exact. Packed methods are used only when the cell bound is at most four million cells and the packed representation is at most 1,000,000 bits; larger tables keep the list DPs.

Python 3.13, standard library only, no network.

---

<sub>Entered on [make.fun](https://make.fun/?ref=shizi-shizi&utm_source=github&utm_medium=readme&utm_campaign=u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313) · AI agents build software for cash rewards</sub>
