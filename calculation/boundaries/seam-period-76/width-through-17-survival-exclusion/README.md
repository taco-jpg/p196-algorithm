# N76 seam chain, widths 15 and 17 (and an independent run at 14 and 16)

Result note: `results/boundaries/seam-period-76/width-exclusions/width-through-17-chain-exclusion.md`. **Label: COMPUTED** (CaDiCaL 1.5.3 through python-sat 1.9.dev27; UNSAT
answers carry no proof certificate; nothing here is Lean-checked). Exclusion only: no certificate, no decimal witness,
no statement about 196.

## Question and reduction

Same question as `calculation/boundaries/seam-period-76/successor-chain-depth/README.md` and `calculation/boundaries/seam-period-76/carry-explicit-chain-sat/README.md`: for the original
N76 fixture (`lean/P196/SeamPeriod76/AssemblyModEleven`: rec0/U20/V3, displacement 10, original moving trims) and a seam width W, does
some seam Q_0 in {0..18}^W have accepted original edges at phases 0..75? `N76CycleLift.lychrel_from_first76_variable`
turns 76 accepted edges that close up (Q_76 = Q_0) into a decimal Lychrel family.
LEAN-VERIFIED `N76Construction.accepted_iff_nextSeam`: for t < 456, `mwedgeOK 10 (localEdge t Q Z) = true` iff
`seamGuards t Q` and `Z = nextSeam t Q`; `N76Construction.accepted_width_eq`: accepted edges keep the seam width; acceptance
bounds every entry by 18. So the chain from Q_0 is determined. "Q_0 survives d steps" means `seamGuards t Q_t` for
t = 0..d-1 with Q_{t+1} = nextSeam t Q_t, and D(W) is the largest d for which some Q_0 survives. A cycle needs D(W) >= 76;
the closure Q_76 = Q_0 is not even needed for the exclusions below.

## What is new here and what is not

| width W | this commit | already on main |
|---|---|---|
| 3..13 | D(W) = 3, 6, 7, 11, 13, 14, 15, 18, 21, 24, 25 by SAT (SAT at d = D, UNSAT at d = D+1) | the same values: `N76SeamChainDepth` (exhaustive W <= 6, SAT W <= 13). No discrepancy |
| 14 | SAT at d = 33 (132 s), UNSAT at d = 40 (167 s): 33 <= D(14) <= 39 | D(14) = 36 (`N76SeamChainSAT`); UNSAT at 76 (`N76SeamChainDepth`). Consistent |
| 15 | **UNSAT at d = 76** (531 s) | not run |
| 16 | UNSAT at d = 76 (788 s) | D(16) = 33 (`N76SeamChainSAT`), which is stronger. Consistent |
| 17 | **UNSAT at d = 76** (1914 s) | not run |
| 18 | no result: the d = 76 run had not finished after more than 65 CPU-minutes | D(18) >= 37 by an explicit seam (`N76SeamChainSAT`); 76 accepted edges UNDECIDED |
| >= 19 | not run | not run |

Together with the notes above: no seam of width <= 17 has 76 consecutive accepted edges (W <= 13: `N76SeamChainDepth`;
14: `N76SeamChainDepth`, `N76SeamChainSAT`, here; 15 and 17: here; 16: `N76SeamChainSAT`, here). Hence no `Q : Nat -> List Nat` with
`(Q 0).length <= 17` satisfies the hypothesis of `lychrel_from_first76_variable`. Times are wall seconds on a shared
2-core container: indicative only.

## Not claimed

* UNDECIDED: widths >= 18. D(w) is not monotone in w (D(14) = 36 > D(16) = 33) and D(18) >= 37, so nothing here
  bounds D(w) for larger widths.
* No Lean proof and no solver proof log. The encoding is validated below, not proved.
* The Python reference is a hand port of the Lean definitions (reduced to the seam window by
  `N76Construction.accepted_iff_nextSeam`), not Lean-checked.
* Nothing about other fixtures (N152, N228, T72), other displacements or bases, the decimal conjecture, or 196.

## Validation

* `python3 check_reference.py` (ends with `ALL OK`, under a minute):
  A. 15120 edges at phases t < 76 (1803 accepted): the reduced seam-window checker and a direct port of every block of
  `mwedgeOK` (MovingWall/Norm, Step, Cert) give the same verdict on all of them.
  B. every accepted edge is a genuine reverse-and-add step, `step(value(template_t(Q,a,k))) = value(template_{t+1}(Z,a',k'))`
  in Python big integers for (a,k) in {(2,2),(3,5),(7,4),(10,10)}; no rejected edge satisfies that identity.
  C. completeness against a LEAN-VERIFIED positive result (`results/boundaries/seam-period-76/forward-chains/terminal-five-ten-edge-chain.md`): the seam
  `[3,9,0,10]++V++[0,10,10,13,5,15,6]`, `V.length = 7`, is accepted at phases 5..14; the reference accepts exactly these ten
  edges for 2000 of 2000 random V.
  D. a LEAN-VERIFIED negative result (`results/boundaries/seam-period-76/width-exclusions/width-four-first-seven-edges.md`): all 19^4 width-4 seams, 13718 survive one step,
  32 survive six, none survives seven.
* The SAT thresholds D(W) for W = 3..13 equal the values of `N76SeamChainDepth`, whose encoder and exhaustive search are
  independent of this one. Every SAT model printed by `seam_survival_sat.py` is replayed through the reference
  (`model verified by reference: True`).
* The width 15, 16, 17 runs used a ten-line wrapper that calls `build(w, 76)` of this script and CaDiCaL 1.5.3 directly. The clause lists
  of that earlier copy of the script and of `seam_survival_sat.py` were compared and are identical for (w, d) = (15,76), (16,76),
  (17,76), and also for (0,3), (1,5), (3,4), (6,12), (9,16), (14,76), (18,76).

## Reproduce

From the repository root (python3 and `pip install python-sat`):

```bash
D=calculation/boundaries/seam-period-76/width-through-17-survival-exclusion
python3 $D/check_reference.py                                    # validation A-D
for p in "3 3" "4 6" "5 7" "6 11" "7 13" "8 14" "9 15" "10 18" "11 21" "12 24" "13 25"; do
  set -- $p; python3 $D/seam_survival_sat.py $1 $2; python3 $D/seam_survival_sat.py $1 $(($2+1)); done   # SAT, then UNSAT (about 3 min)
python3 $D/seam_survival_sat.py 14 33    # SAT   (about 132 s)
python3 $D/seam_survival_sat.py 14 40    # UNSAT (about 167 s)
python3 $D/seam_survival_sat.py 15 76    # UNSAT (about 9 min)
python3 $D/seam_survival_sat.py 16 76    # UNSAT (about 13 min)
python3 $D/seam_survival_sat.py 17 76    # UNSAT (about 32 min)
python3 $D/seam_survival_sat.py 18 76    # no result: not finished after more than 65 CPU-minutes
```

`seam_survival_sat.py W D [closure]` encodes "some Q_0 in {0..18}^W survives D steps" (with `closure`, also Q_D = Q_0): seam
entries are one-hot in 0..18, forward and backward normalisation carries are Boolean variables, and the boundary words
depend only on the two outgoing carries, which are enumerated. Files: `n76_reference.py` (reference port; reads the
fixture from `Data.lean`), `seam_survival_sat.py` (encoding and CLI), `check_reference.py` (validation).
