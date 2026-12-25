# Original32 fifth restriction and paired predecessors

Status: complete Lean source with independent source-only PASS, Git blob `3572edb436f4b129dc709b8608041ce9b74e2257`. Compilation, official replay and endpoint audit remain pending. No census or solver was run. Existing sources remain unchanged.

Dependency context: reviewed Terminal32ThirdNineBound source80f313745331761dbd45ab3bbdd7e6c86e0a24d3 and review9f0e0c130c022d7e65a3820f4f1e5c646554ac2c; Terminal32FourFifteenBound source137cd64cb36f4b336e6d7ce6306b640f9e98d3b7 is independently source-reviewed at3bc2ce0dff8021d436a4b5063a021e522d46ed3d, canonical-pending.

## Exact statements

Under original caps, separate b=0/80/160, and actual32.take4=[18,1,4,7], the actual32 fifth coefficient is9 or at least11. With actual33.take4=[10,5,11,11], the same source32.take5 is[18,1,4,7,13], and actual31.take5 is[8,10,11,13,6] with actualH31(5)=0.

## Same-row derivation

The actual31 depth2/3 inverses already used by137cd fix source31 first-three[8,10,11]. Its depth4 target32 fourth7 gives source31 fourth13 and actualH31(4)=0: the quotient is1; the source fourth9/c1 wrap gives target0, while the large branch solves2w+c-19=7.

On the SAME original30 depth5 edge to31[8,10,11,13,V], the first middle coordinates retain source30 second4/13, third7/16. The fourth target13 then forces source30 fourth6/15. When that fourth is6, the next output V has a nonnegative low addend and high addend6 or7, hence V>=6. When it is15, the high addend is5 or6, hence V>=5. Thus actual31 fifth v>=5.

On the SAME original31 depth5 edge, its source is[8,10,11,13,v] and target[18,1,4,7,T]. The fourth output7 fixes the actual quotient (v+c)/10=0. The fifth output is
  T=(v+1)%10+(v+c)%10.
Therefore v+c<10. The valid v9/c0 wrap gives T9. Otherwise5<=v<=8 and the output is2v+c+1>=11. No coefficient9 case is discarded.

If actual33.take4=[10,5,11,11], the pending137cd companion fixes actual32.take4=[18,1,4,7]. Its original moving32 depth5 projection has fourth target equation
  s%10+(7+(s+c)/10)%10=11.
The already-bounded quotient0/1 gives s4 or13. The generic fifth domain above removes4, so actual32 fifth13. Substituting T13 in the original31 fifth equation yields v6,c0, giving actual31.take5=[8,10,11,13,6] and actualH31(5)=0.

## Limits

This result is a predecessor restriction, not a full A exclusion. It does not reprove the separate root36 sixth bound or change the reviewed backward producer05aed426c9ced3c60a8d7b4a781447acf22207f1. The complete source retains the actual30 depth5 and actual31 depth4/5 carries separately and binds the original moving32 depth5-to33 depth4 crop.

## Source structure

Eleven copied declarations are exact137cd64/82d074 bodies. Four finite lemmas handle the actual31 fourth inverse, actual30 fifth lower bound, actual31 fifth domain and actual32 fifth alternatives. One private actual-history adapter retains both carry depths and serves both public endpoints. Accepted WidthSix supplies all five-cell projections; the only new direct import is reviewed FourFifteen. Original symbolic note9efae124f81dbc94ef345bfcbfc0c24e2c6b298e remains preserved separately.
