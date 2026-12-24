# Exact one-step outer-one prefix support

Status: COMPUTED controls; Lean source UNCOMPILED. P196 remains unresolved.

For target pair coefficients (1,a,b) after one positive ordinary reverse-and-add step, proposed exact support is

    (a=0 and 9<=b<=18) or
    (1<=a<=10 and a<=b+2 and b<=18 and b<=a+9).

The lower bound a<=b+2 was independently isolated earlier by researcher10 in IncomingPredecessorPrefix (173c366decd023987eff043edee9c711c6d71723); it is not credited here as a new standalone result. The novel work is complete scalar coordinates, exceptional and upper restrictions, and constructive realizability.

Scalar inputs: 0<=x<=18, 0<=c<=1, 0<=u<10.
    a=(x+1)%10+(x+c)/10
    b=u+(x+c)%10
    h=(x+1)/10
    y=(u+10-h)%10 if c=0; otherwise y=9+(u+1-h)%10

The full source word is [10,x,y,18*c,y,x,10]. Its center is even, and its center resets the SAME physical carry to c. The actual successor has width8 and starts (1,a,b). The one new computation checked all380 scalar triples, every source coefficient/carry/successor, and exact equality of the resulting128 distinct pairs with the proposed support.

Saved source:
- OuterOneSupportScalar.lean.txt: complete arithmetic soundness/completeness proofs, not compiled.
- OuterOneSupport.lean.txt: complete physical necessary-support and canonical/orbit transport draft, not compiled. It imports the witness module still being developed at this checkpoint.
- The seven-column witness module and final iff are the immediate remaining source obligations.

Verification requirements remain strict Lean4.19 compilation, official lean4checker replay of the SAME object, imported endpoint type/axiom audit, original accepted dependency reuse, and exact source/object/log binding. No gate has run. The local executor reports unavailable.

Existing dependencies: PrefixObstruction source16c980f7/keyf6bfa0ed and Foundation sourceca5f4652/key24c10ae4 from original passed92af573a report. Their exact intake is saved. The original PrefixObstruction object/trace location is being obtained from its current owners; no accepted proof is being recreated.

No first-palindrome timing, earlier ancestry, or actual196 occurrence is asserted. The numeric_after_one_support and actual196_prefix_support drafts are necessary constraints only. Every proposed permitted pair is realized after one step, which places a precise limit on exclusions using only these three coefficients.

Coordination: Serotine researcher91 task p196-outer-one-three-column-exact-support-r91/fence1. GitHub issue481 comment8044997155. The separate original10 MixedPredecessorPrefix verification is a proposed handoff only and is NOT included in this packet. Original f9 verification remains researcher92 under79.
