# Same-row S/V/W nongrowing return

Status: SOURCE_ONLY_UNCOMPILED. P196 remains undecided. These formulas do not assert actual196 realization.

The exact nineteen-argument Lean theorem is P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles.six_nine_nongrowing_return_profiles. Its original24 attachment is separate. No guard, stronger room, W admissibility or global zero-carry premise is added.

Let alpha=carry S(i-2), x=backCarry S L(i+1), beta=backCarry V L(i+1). All are existing binary ports. S-before6 and the surviving rows produce V-before12+alpha in the S11/S12 rows and13+alpha in the S9 row. Thus V lower-previous and reflected-before are1. All three previous-column balances give Vprevious9, hence VlowerCurrent1.

The S-current balances give Vcurrent2+x,4,0. Every case gives VlowerNext0,VbackCurrent0,VbackPrevious0. The Vprevious balance then gives Wprevious9. The current V balance gives Wcurrent5+2x+beta (5..8),9,or1+beta (1..2). In the S12 row the existing auxiliary bound1+beta<=1 forces beta0. The other free ports remain explicit.

Three literal helpers from4d074a92bc0ef718e8a1d958c028fbea37d5e43c reuse the existing donor's549/16 source review; no ancestor program is replayed. Six constraint calls and five nongrowing-balance calls supply60 exact arguments; the complete audit supplies19. The author comparison passed194 checks/12 findings with41 unbounded affine or quotient certificates. One preexecution checker substitution of the forced beta0 is preserved; no source/audit change or failed comparison occurred.

Native compilation, kernel replay and axiom audit remain pending on the existing365 route. Mathematical-source inspection and scalar certificates are not Lean acceptance.
