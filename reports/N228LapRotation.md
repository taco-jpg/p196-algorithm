# N228 whole-lap rotation and a class-2 root representative

**LEAN-VERIFIED:** one module / four audited endpoints. Independent semantic review and the unchanged public build, official kernel replay, and axiom gate passed.

An accepted width-18 N228 seam whose root mass is `2 mod 3` has an accepted whole-lap rotation whose root mass is `2 mod 9`. Consequently the selected mass-2 branch represents the entire class-2 seam-feasibility problem. This is an existence equivalence within that class; it does not establish a relation between the corresponding ordinary seeds or preserve a proposed entry from the orbit of 196.

## Exact physical rotation

For `j : Fin 3`, define

```lean
rotateLaps Q j t = Q ((t + 76*j.val) % 228)
```

The endpoint `rotated_first228` proves `First228 (rotateLaps Q j)` from the actual original `First228 Q`. The seam words are rotated; the original pieces and trims still belong to absolute phase `t`.

For each `t < 228`, the proof takes the already accepted absolute edge `u = t + 76*j`, which is below 456. The published `all456_from_first228` supplies that edge with the correct modulo-228 source and target. Source coefficient bounds follow from the original acceptance predicate. Applying the shared `localEdge_mod76` equivalence to both `u` and `t` transports the same two seam words, since `u % 76 = t % 76`. The target arithmetic retains the actual wrap `(t + 1) % 228`; no new early closing assumption is introduced.

`rotated_width18` preserves the width requirement by selecting the same original seam rows modulo 228. Neither theorem requires a root-mass hypothesis.

## Choosing the representative

The previously proved actual root relations give

\[
M_{76}\equiv7M_0,\qquad M_{152}\equiv4M_0\pmod9.
\]

If `M_0 % 3 = 2`, its residue modulo 9 is one of 2, 5, or 8. The representative is selected as follows:

| Original root residue modulo 9 | Lap shift `j` | Rotated root | Rotated root residue |
|---|---|---|---|
| 2 | 0 | `Q 0` | 2 |
| 5 | 2 | `Q 152` | 2 |
| 8 | 1 | `Q 76` | 2 |

`class2_mass2_representative` combines this selection with preservation of actual acceptance and width. `class2_existence_iff_mass2` proves the exact existential equivalence

```lean
(∃ Q, First228 Q ∧ Width18 Q ∧ (Q 0).sum % 3 = 2) ↔
(∃ Q, First228 Q ∧ Width18 Q ∧ (Q 0).sum % 9 = 2)
```

Thus separate seam-feasibility searches in root residues 5 or 8 cannot add an existence branch beyond the selected residue-2 representative. This does not identify arbitrary constraints on a particular ordinary seed with their rotated versions. In particular, the theorem does not justify discarding a distinct reachability condition unless that condition is separately shown to survive the rotation.

## Attribution and verification

Temporal cycle rotation is an existing idea. The scoped repository audit found the existing `CentreEndpointDensity.rotate_cycle` for a different endpoint-state cycle and MovingWall spatial list rotations. Those APIs do not supply this original absolute-phase N228 statement. The present proof reuses the published N228 all-456 lift, shared physical 76-phase reduction, actual coefficient bounds, and actual mass relations; it rederives no scalar recurrence or charge table.

The final source passed its first bounded compilation and official kernel replay under Lean 4.19.0, using 3.668582 CPU seconds in total with peak RSS 483860 KiB. The established one-CPU, 8 GiB, 1200-second limits were retained. The four endpoint axiom lists contain only standard axioms. The eight-module N228 core and separate seven-endpoint modulo-11 candidate remain unchanged.

This package creates no numerical model or solver invocation. It neither supplies an accepted seam nor covers roots outside class 2 modulo 3. It makes no claim of minimal period 228, equality between ordinary seed orbits, 196 orbit membership, or a decision of the 196 conjecture.

The unchanged `python3 tools/verify.py --changed 08a60c1d3050690fbfa80ce5c7e046520ccd646d` gate passed the public module build, fresh official kernel replay, and all four endpoint audits in99.029755 seconds wall time,57.165632 CPU seconds, with500024 KiB peak child memory. Source and registry bytes match the frozen reviewed candidate.
