# MovingWallWideCorridor — comoving moving-wall SAT of the N76 inner band at corridor widths 12, 14, 16, plus neighbours (exclusion only)

Label: COMPUTED, negative (python-sat CaDiCaL 1.5.3; UNSAT answers carry no proof certificate). No decimal certificate, nothing Lean-checked.
Scope: `hunt_mws5.py` / `mw_sat5 comoving` unchanged: base 10, lattice rec0, clock `10`, corridor `floor(sD/N)` (= `N76AssemblyMod11.displacement`), the hunter's full symmetry-reduced job list (rU in {0,2,4,6,8}, all band phases and rotations, mod-9 charge filter). Every cell below: 0 SAT, 0 undecided.
- (N,D)=(76,10), inner band (10,10,4) of the N76 fixture (`SeamPeriod76/AssemblyModEleven/Data.lean`): Wcor=12 (inside 210/210 over all 7 bands), 14 (15/15), 16 (15/15). `results/N76SeamChainSAT.md` reaches the same conclusion for W=12,14,16 with a different encoder (N76 seam checker): no discrepancy.
- (76,10), bands (18,0,0),(12,6,0),(18,9,0),(6,12,0), not the N76 band: Wcor=18, 120/120; band (18,0,0) with rU=0 only: Wcor=14,16,18,20,24,30, 6/6 each. (28,10), all 7 bands: Wcor=16, 210/210.
UNDECIDED: (76,10) band (10,10,4) at Wcor=18, the seam length of the N76 chains (first two jobs unresolved after 600 s CaDiCaL plus ~170 s Kissat; stopped); Wcor 13, 15, 17 and every width >= 19 for that band; every other (N,D) family above the widths recorded in `reports/MovingWallFormatAndWireNoGo.md` (N=52,60,68,100, (104,20), D=0, rec2, W0; (28,10) only at Wcor=16).
Meaning: no comoving wall of corridor width 12, 14 or 16 exists for the N76 fixture band. `N76CycleLift` allows a seam of any width, so the N76 line stays open; this gives no step toward a certificate.
Limits: one solver, answers rest on the encoder in `mw_sat5.cpp`; that a width-w N76 seam lies inside the Wcor=w corridor is by inspection, not machine-checked.
Controls: (52,10) Wcor=10 reproduces the recorded 210/210 UNSAT; `mw_sat5 rooted` (rec2, N=8, W=11) returns SAT through the shims.
Reproduce (`pip install python-sat`): `calculation/moving_wall_wide/sweep.sh 16 600 rec0:76:10 -- "10,10,4"`; every cell with timings and commands: `calculation/moving_wall_wide/summary.txt`.
