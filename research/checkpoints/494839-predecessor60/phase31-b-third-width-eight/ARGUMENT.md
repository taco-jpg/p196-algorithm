# Third B arm: width at least eight

## Statement

For original `capsB width rows = true`, independent `b=0/80/160`, and the same original prefixes

- actual31.take5 = [8,10,10,9,13],
- actual27.take5 = [14,13,6,8,11],
- actual25.take5 = [8,12,10,7,12],

the endpoint proves `8 <= width`. It does not assume a width or an inward carry and does not exclude the full B arm.

## Existing necessary history

The reviewed source6b4c supplies width at least7, actual H25(6)=0, and two correlated sixth histories. The lower history has actual H27(6)=0 and original28.take6=[9,7,13,17,3,1]. The higher history has actual H27(6)=1 and original28.take6=[9,7,13,17,3,6]. These are actual rows at the same independent offset, not freely chosen local profiles.

## Width-seven contradiction

Assume width is7. The accepted scalar-tail theorem identifies the seventh coefficient of each actual row with its own scalar. The accepted full-edge physical projection independently identifies its high carry at depth7 with that row's scalar carry. The original caps hypothesis remains at its original width throughout these projections.

The exact high-carry recurrence at actual25 depth6 therefore says

`H25(6) = (scalar(b+25) + scalarCarry(b+25)) / 10`.

At offsets0,80,160 the scalar/scalar-carry pairs are respectively(16,1),(10,1),(4,0). Since H25(6)=0, only b=160 remains. No rows from different offsets are identified.

At b=160, actual27 has seventh coefficient16 and high boundary carry1. Its own depth6 recurrence forces H27(6)=1, selecting the higher reviewed history and hence original28.take6=[9,7,13,17,3,6].

Actual28 then has seventh coefficient14 and high boundary carry1. Its source prefix is exactly[9,7,13,17,3,6,14]. The accepted actual-prefix projection at source28 depth7 is a moving edge to target29 depth6. The sixth target coordinate is

`14 % 10 + (6 + (14+1)/10) % 10 = 11`.

The full original28 low-carry recurrence is contained in the literal partial edge; the adapter does not substitute a separate inlet. The appended coefficient and target take/getD conversion are normalized explicitly.

Source2fb already supplies actual H29(5)=0 for the original31 premise. The actual29 depth5 recurrence now reads

`0 = (11 + H29(6)) / 10`.

This is impossible for a natural-number carry. The final contradiction requires no chosen H29(6), no further target tail, and no additional tail-obstruction theorem.

## Proof and API accounting

There are five complete copied structural declarations: moving_output, take_succ_getD, getD_at and high_carry_step from6b4c; caps_edge from11e038. There is one new public adapter and no new private arithmetic lemma. Direct imports are the accepted PrefixWindowCaps, ExceptionalHead, JointPhysical and Tail modules plus reviewed source-only BThirdSixthHistory and Earlier modules.

The full-edge projection supplies the actual high boundary carry. The partial-edge projection retains the original omitted suffix. Only the exterior phase is shifted by the accepted API.

## Verification status

Complete source and all package bytes are preserved as immutable Git blobs and read back. Independent source review is pending for this new endpoint. No Lean invocation, native proof evaluation, census, solver, official replay, endpoint audit, archive operation, cache installation, ledger write or ref mutation was performed. Source-level completeness is not canonical acceptance.
