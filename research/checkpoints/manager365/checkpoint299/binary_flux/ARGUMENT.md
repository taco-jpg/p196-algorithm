# Complete binary-origin interior-return control

Status: DATA_VERIFIED_LEAN_UNCOMPILED.

## Exact result
The complete physical word A has width 21:
[10,18,0,2,0,11,9,8,2,5,18,5,2,8,9,11,0,2,0,18,10].
Its exact consecutive paired-column words have widths:
A 21 -> rho 22 -> u 22 -> v 22 -> q 22 -> h 23 -> p 23 -> g 23 -> R 24 -> S 24.
The true terminal carry modes are 1,0,0,0,1,0,0,1,0; S has terminal carry 0.

All ten words are admissible, including every reflected pair and every actual self-reflected center. All nine entire maps are retained. The original Growing1018Ports, Forced11922Ports, ThreeZeroNinePorts, SixZeroEighteenPorts and the q3=1/q4=17 correlated cuts hold on these same words.

The growing-coupled nine state holds at every index from 3 through 4. Its first low exit after start 3 is j=5, with g5=2. The least subsequent carry return is r=6, with g6=18 and g7=9. This is a genuine interior return: r+1=7<W=22. Both whole SourceGuard g 23 and the all-position S<=9 condition hold, including both exteriors and the centers.

## Binary-origin flux
K_i=4*c_rho(i)+2*c_u(i)+c_v(i) is evaluated from the actual three carry vectors. It is not an independently selected integer in 0..7.
At the return:
I6=42, O6=12, I7=51, O7=65, rho5=2, rho6=1, rho7=18.
Therefore:
32*rho7 + I7 + 10*O6 + 9 = 576+51+120+9 = 756,
32*rho5 + I6 + 10*O7 = 64+42+650 = 756.
In particular the reflected K15=7 comes from the three real bits all equal to 1. Ordinary K6=K7=0 does not prevent this compensation.

Thus the proposed incompatibility of the nine-unit flux with these physical earlier G/F maps and their correlated ports is false. This result does not exclude any surviving actual196 branch.

## Verification and formal scope
The independent verifier computes every carry through exact BigInt prefix quotients and every next word from the full decimal digits of its weighted sum. It passes 1373/1373 checks. A separate literal imported-predicate checker passes 168/168 fields for the complete growing-coupled before/exit/first-return/post-return predicates. Existing retained-port checks all pass. Source/type/body comparisons pass 65/65.
The Lean source and full 2-query/10-argument audit were written and whole-read only. No Lean parser, compile, kernel replay, provider proof or native run occurred.

The arbitrary ordinary decimal seed 590106541392144501095 independently reproduces these complete column words, with its first relative palindrome at step 10. This is numeric DATA evidence for physical realization, not an identification with the 196 orbit. No absolute clock or FwdW3 membership was supplied.

## Missing actual hypotheses
SameAncestralWords in unchanged source 6232bb5c451c9513ee7814c431432b8c8668d16a also requires Canonical(orbit 196 (tau-4)) a L and 100<=tau-4, plus the full actual digit maps and original FwdW3 memberships. This physical certificate does not supply those actual predicates.
The accepted Foundation numeric196_width_bounds and canonical decimal-length uniqueness force L>=28 for that oldest actual row. Hence this width-21 physical certificate cannot instantiate the retained old actual clock. This age qualification does not exclude a wider physical control or the actual q3=1/q4=17 branch.
No new FwdW3 lookup was performed. The separate exact actual-width lemma is a subsequent source-only attachment, not a premise added to this closed consistency certificate.

## Construction history
Finite negative observations were retained without universal conclusions. Local 18->9 cells were first kept separate from complete words. An earlier full center closure gave g7=0 and was explicitly rejected as an 18->9 witness. Exact carry-state continuation then gave the present full center-closed witness. Search stopped there.
The assembled single-facade construction reproducer is preserved but was not rerun after the stop instruction. The original executed components and exact outputs remain in the historical carrier. The preceding proposed reproduction cell aborted before dispatch.
