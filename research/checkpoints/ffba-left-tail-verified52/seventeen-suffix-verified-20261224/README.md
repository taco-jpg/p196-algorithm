# SAME-B17 complete phase31 suffix — verified

P196 remains UNDECIDED. This packet preserves the original successful e2eb run 和 failed07090 source/log/receipt.

Under the SAME ReturningLeftCap0 Q, Q12=P++[2], both original phase15 traces 和 B=12::9::9::17::J, retain the entire accepted e655 conclusion. Write Q29=10::v::V, c=exitCarry V.reverse1, s=2v+1+c, M=aligned V0 1. The complete phase30 map gives Q30=0::s::M 和 Q31=(s-9)::N, with N=phase30AfterSecond M s. Thus N=Q31.tail, N.length=V.length+1 和 N≠[]. Its terminal coefficient2+exitCarry M1 remains.

In the actual k23=1/c=0 branch: v5, Q31.head2, Q33.head9, exitCarry N.reverse0=1. Write V=b::Y, M=m::L, N=n::S; e=exitCarry Y.reverse1, r=exitCarry S.reverse0. The necessary rows are:

|b|e|m|n|r|
|---|---|---|---|---|
|3|1|7|9|1|
|4|0|8|10|actual bit|
|8|0|16|9|1|
|8|1|17|10|actual bit|
|9|0|18|11|actual bit|

Full L=aligned Y0 1 和 S=phase30AfterThird L m remain, with (m+1)/10=(m+exitCarry L.reverse0)/10. In particular Q29.third belongs to {3,4,8,9}. No whole-branch exclusion or row realizability is asserted.

## Lean endpoints

Module P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSeventeenSuffix; namespace UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenSuffix:

- phase30_two_head_source_suffix
- phase30_ten_second_tail_factor
- returning_nine_nine_seventeen_suffix

## Original verification

Original69244/run20261225T225519284911Z: compile15.31004374099939s 和 SAME-object official replay7.492404126998736s, exits0/0. Three in-module audits report only propext/Classical.choice/Quot.sound; the middle endpoint uses propext/Quot.sound. Original537 context reused225 accepted imports,0rebuild/replay. No separate imported audit.

Source e2eb3b6d81ff1daaef958b8a355fc75f289c791df8247dcbcbb309ac9072821a.
Object8922ee5a7da31c4d5fa3d4fd82e56b083f890a91dd336bbe59bfac576e1c2691.
Receipt ee6e596548ea6f953175a2eeaf3195b0d365445cab79c24206eb9feb9336ced0.

Full Root source/math/API review e3e97abf covered325checks/33 exact accepted sources. Its proof-mechanics conclusion missed one simplification-order defect: unfolding HeadState before rewriting the known Q31 head2 normalized headD too early. The exact repair rewrites the head in a copied state hypothesis first. All public statements 和 all other source bytes are unchanged.

Original07090/77379 failed10.799332854s, receipt7230b31d/logdc10c5af; the entire attempt remains unaccepted. The corrected source alone has original compile/replay acceptance. The further two-row continuation from the actual Q33 reverse outlet remains a separate source pending its own verification.

