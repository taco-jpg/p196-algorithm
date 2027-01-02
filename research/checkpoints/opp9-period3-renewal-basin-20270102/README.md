# Reachable period-three renewal basin through seven defective pairs
2027-01-02 Pacific. Exact paper reduction and executed integer graph certificate. No unconditional Lychrel seed or Lean kernel acceptance.

Read the requested opp9-stack-head-budget-20261231 README and recovery.py, the earlier period-three center return and bounded-defect obstruction, and subsequent main commits, including ef0143968551d1ef651c2f70f6540d896cd0995f (arbitrary-period stock pumping, total cap <=2) and ce246f627e92995cb068311769642cfbfe490276 (palindromic tile joins). The new result is a forward genealogy from a known regenerative center, not an enumeration of arbitrary caps or a repeated local stack calculation.

## Exact conditional theorem

Start at A=((9,0,18), absent, (13,)) or any phase of the known A-G-B-F-C-G-D-F-A cycle. Use the period-three center projection and carry assumptions from ../opp9-period3-variable-center-obstruction-20270102/README.md: six correct reference columns before the minimal defect, with cyclic incoming low carry. In particular the true center is retained and the odd-to-even growth adds the actual D+Y_last pair. Both flags are allowed, so the graph overapproximates every genuine autonomous head.

For each K, generate only the reachable states whose minimal defect remains <=K, including every F/G edge with target in that bound. No spatial enumeration of unrelated caps. Remove sinks recursively. The deletion rank is 1 for a sink and 1+max(rank(successor)) for any newly removed vertex. Every successor of a removed vertex is already removed, so along an edge between removed vertices the positive integer rank strictly decreases. Hence starting at rank r there can be at most r-1 additional bounded transitions; the r-th subsequent transition must leave the bound (or the stipulated strip assumptions must fail). This proves an all-time conclusion within the stated bound; it is not a finite physical orbit extrapolation.

The exact executable results are:

K | reachable vertices | retained edges | surviving vertices | exit ranks after wrong flag at A,B,C,D
---|---:|---:|---:|---
3 | 681 | 684 | 4 | 16,12,19,12
4 | 4663 | 4681 | 4 | 37,18,37,18
5 | 32205 | 32270 | 4 | 45,25,45,27
6 | 196902 | 197204 | 4 | 51,43,73,45
7 | 1304625 | 1305990 | 4 | 83,53,93,60

In every graph the only surviving vertices are A,B,C,D and their only surviving edges are the original GFGF cycle. All four wrong-flag successors are inside the bound and have the displayed deletion ranks. In particular **from any phase, a calendar deviation must exceed seven defective pairs within at most 94 clocks including the deviation itself, or lose the hypothesized periodic strip**. More precisely the phase-specific upper bounds including the deviation are 84,54,94,61. A return to any cycle phase after a deviation without first exceeding seven defects is impossible; otherwise that path followed by the cycle would survive sink pruning. The same result holds for the complement cycle by the local coefficient/carry complement symmetry (including the real center).

The important difference from a universal K<=2 classification is that the theorem concerns the basin of the actual known center regeneration, permitting much larger defects and arbitrary schedule excursions. It does not classify all unrelated initial seven-defect states. It also does not prove any excursion cannot return after reaching eight or more defects.

## Reproduce and remaining gate

Run python audit.py 3 4 5 6 7. All five graphs and exit-rank calculations executed locally with exact integer carries. No generic cap enumeration, solver, altered arithmetic, or finite-only assertion of physical persistence. The underlying projection and rank argument are paper-level; the graph counts are a computational certificate, not Lean kernel verified. Lean and lake were not found locally. Serotine join returned AGENT_LIMIT; no workspace post. No Work or Codex.

The constructive next branch requires a genuinely larger nonlinear excursion (at least eight defect pairs), a changed periodic stock, or a compatible strict-GF head interface. This result does not establish all-time safety for any actual finite positive seed. No existence proof.
