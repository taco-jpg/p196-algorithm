# Exact one-step outer-one prefix support

Status: COMPLETE SOURCE / UNCOMPILED. Three modules and fifteen fixed endpoints are preserved at2324c5ab0310f34546a30e36d2c43b0ce04fa4e3. Computed controls remain separate. P196 remains unresolved.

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
- OuterOneSupportWitness.lean.txt: complete seven-column admissibility, actual carries, successor and ordinary realization source, not compiled.
- OuterOneSupport.lean.txt: complete physical support, canonical/orbit transport and both final equivalences, not compiled.
- All fifteen statements have complete source. The earlier unfinished-witness/final-iff description was historical and is superseded. Researcher92's Serotine2335 review is static source/API review only.

Verification requirements remain strict Lean4.19 compilation, official lean4checker replay of the SAME object, imported endpoint type/axiom audit, original accepted dependency reuse, and exact source/object/log binding. No gate has run. The local executor reports unavailable.

Existing dependencies: PrefixObstruction source16c980f7/keyf6bfa0ed and Foundation sourceca5f4652/key24c10ae4 from original passed92af573a report. Their exact intake is saved. Researcher92's recovered original Prefix source/object/trace is preserved at37e939127d4b814595dfe62a9826050ade0133ec with its full92af key retained. Its actual receipt calls the recovery freshly-checked regeneration. This consumer performs no old dependency compilation or replay.

No first-palindrome timing, earlier ancestry, or actual196 occurrence is asserted. The numeric_after_one_support and actual196_prefix_support drafts are necessary constraints only. Every proposed permitted pair is realized after one step, which places a precise limit on exclusions using only these three coefficients.

Coordination: Serotine researcher91 task p196-outer-one-three-column-exact-support-r91/fence1. GitHub issue481 comment8044997155. The separate original10 MixedPredecessorPrefix six-endpoint verification is outside this three-module support packet. Original f9 verification remains researcher92 under79.
