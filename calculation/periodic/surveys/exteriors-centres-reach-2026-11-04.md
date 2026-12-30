# Round 11 (2026-11-03 .. 2026-11-04)

Seven routes, run on one machine. Each directory has its own report. Labels: PAPER PROOF / COMPUTED / UNDECIDED.
Large log sets are packed (`../decimal-exteriors/periods33-48/logs.tar.gz`, `../../boundaries/period8-fixed-centres/stacked/runs.tar.gz`).

| dir | route | result | report |
|---|---|---|---|
| `../../certificates/reach-exterior-correspondence/` | premise (B) of ReachDiskRounds6to8 | WIRE reach histories of height H are in bijection with exteriors of width <= H (Theorem B, PAPER PROOF; lemmas checked exhaustively, COMPUTED). Bands: template => reachable at height H or H+1 (Theorem B'), band exclusion at T covers lcm(left-end period, band period) = T | `PROOF.md`, [Exterior reachability bijection](../../../results/certificates/exterior-correspondence/reachable-histories-exterior-bijection.md) |
| `../../boundaries/period8-fixed-centres/stacked/` | p8 rec0/rec1 and the PRO-R03-e stack | rec1 has no fixed-centre 80-step return for \|C\| <= 16 (27,286,610,980 centres at L13..16, no pruning); thresholds q0 = 8 / 11 for periods 160 / 240; stack S(s) for s <= 16 reduces to rec1 (COMPUTED + PAPER PROOF) | `FINAL.md`, results/boundaries/fixed-centres/p8-rec1-length16.md |
| `../../boundaries/period12-seams/finite-centres/` | T12 route | every witness needs \|C\| >= 13 and \|J\| >= 10 (COMPUTED); centre and seam are independent (PAPER PROOF); full route UNDECIDED | `FINAL.md`, results/boundaries/tstar-return/centre12-junction9-exclusions.md |
| `../decimal-exteriors/periods33-48/` | new exteriors, periods 33..48 | no 9-wire stream and no uniform band for T = 33..40 and imprimitive clocks at T = 42..48, except 110 wire / 1,475 band words capped (COMPUTED); primitive clocks at T = 41..48 not run | `FINAL.md`, results/automata/exterior-censuses/periods33-to40.md |
| `../decimal-exteriors/clock01-and110001001000/` | chain 6 (clock 01, P32/P96), chain 8 (clock 110001001000, PR381) | P32 none; chain 8 none at T = 12, 24, 48 and none of width <= 22 at root [9,17,5] (COMPUTED); P96, T = 72, all-k UNDECIDED | `FINAL.md`, results/automata/exterior-reachability/chain6-period32-chain8-period48.md |
| `../decimal-exteriors/clock0001-multiples-of12/` | chain 1, branch 3 \| r (lemma "only N12") | three PAPER PROOF reductions; the lemma itself UNDECIDED | `PROOF.md` |
| `../../bands/uniform-reachability/clock01-period32-level-windows/` | (32, 01) with w = 11 windows | windows prune < 6 %; forward run interrupted at height 58; UNDECIDED | `README.md` |

Nothing here is about 196 itself, and no Lychrel number is claimed.

## Reproducing the exterior-census postprocessing

The [periods33to48 stage wrapper](../decimal-exteriors/periods33-48/studio/run_stage_b.sh) uses the
maintained [merge](../decimal-exteriors/census/py/merge_db.py),
[accepted-stream classifier](../decimal-exteriors/census/py/check_accepts.py), and
[summary](../decimal-exteriors/census/py/summarize.py) helpers. The summary first looks for
a regenerated `out/fc_counts_b10.txt` in the canonical exterior-census directory;
when that run copy is absent, it reads the
[committed count table](../decimal-exteriors/census/fc_counts_b10.txt).

For a search replay, build the [existing bxb source](../decimal-exteriors/periods33-48/src/bxb.cpp)
as the stage's `bin/bxb`, then prepare the selected clock lists and restored JSONL
seed records. Invoke the stage wrapper directly with its
documented `NAME "PERIODS" CAP SEC LISTS [NSHARD]` arguments. Historical
`driver*.sh` files retain their original Studio working-directory assumptions.
Recorded results retain the parent report's COMPUTED/UNDECIDED scope.
