# Original21 seventh2/H21(7)=0 cut 和 unique A1 prior history

Status: complete Lean source; independent review, native compilation 和 replay pending.

## Exact original-row statements

The generic endpoint takes only original caps, an independent b in {0,80,160}, actual Q21.take7=[9,5,13,6,7,7,2] 和 actual H21(7)=0. It concludes False.

The A1 consumer keeps the original31 prefix [8,10,10,9,13], original27 prefix [14,13,6,4,6] 和 original25 prefix [8,12,10,1,1]. It derives width>=8 和 the unique paired history:

- Q21.take7=[9,5,13,6,7,7,6], H21(5)=0, H21(6)=0, H21(7)=1.
- Q22.take7=[18,11,6,13,14,14,13].

No H26(6), H22(7), arbitrary earlier row or additional width hypothesis is selected. This is a prior-history refinement, without a whole-A1 exclusion claim.

## Width 和 accepted actual20 inlet

The seven-entry actual21 prefix supplies width>=7. Equality width7 would put its seventh coefficient2 at the scalar tail. The accepted scalar21 values at b=0/80/160 are10/4/16, so width>=8 follows internally.

The accepted original20-to22 profile supplies Q20's second15, third9 和 actual H20(3)=0. Its accepted bulk head is12. Thus the same original20 row starts [12,15,9]. The depth4 moving crop into original21[9,5,13] gives fourth20=3. The argument uses H20(3)=(fourth20+H20(4))/10 directly, keeping the actual depth4 carry.

## Moving depth5 through depth8

Write q,r,z,u for the actual original20 coefficients at indices4,5,6,7. Every inward carry in each crop is the carry of the full original20 row at that crop depth.

The depth5 coordinate with target fourth6 gives q=3 or12. The depth6 coordinate with target fifth7 gives r=4 or13. Both q/r combinations remain independent. The low carry identities are:

`(r+q/10)/10=r/10` for q in{3,12},r in{4,13};

`(z+r/10)/10=z/10` for r in{4,13},z in{3,12}.

The depth7 target sixth7 reads
`(z+r/10)%10+(r+(z+H20(7))/10)%10=7`.
Its bounded quotient0/1 split gives z=3 or12. This is the sole new scalar lemma.

The depth8 target seventh2 then reads
`(u+z/10)%10+(z+(u+H20(8))/10)%10=2`.
The exact previously reviewed scalar inverse gives z=12,u=9,H20(8)=0, including the coefficient9 crossing. Therefore the actual source prefix is
[12,15,9,3,q,r,12,9]
with q3/12 和 r4/13.

## Full original moving regular-nine witness

The physical source20 ports are leftLow(b+20,cut(b+20))=1, clock(b+20)=1, advance(b+20)=1, separately checked for all three offsets. Normalizing the complete actual source prefix through depth8 gives lowCarry20(8)=1 for every retained q/r pair. The source eighth coefficient is9 和 actual highCarry20(8)=0.

The full original caps edge from b+20 to b+21, source depth8, therefore has precisely the accepted MovingNineTail regular obstruction: source L8=1/H8=0, target actual H21(7)=0. The target carry is the explicit original hypothesis. No odd-phase stationary-nine claim or unconstrained inlet is used. Source H20(6) 和 H20(7) remain unspecified.

## Thin original A1 consumer 和 provenance

The reviewed two-prior A1 API produces two paired21/22 histories. Applying the generic cut to its seventh2/H21(7)=0 branch removes exactly that branch; the seventh6/H21(7)=1 branch is returned unchanged.

Twelve complete helpers are copied exactly: eleven from4a37 和 caps_edge from13994, also exact914e. One scalar lemma 和 two complete public actual adapters are new. Seven imports comprise six accepted foundations 和 one source-reviewed research module. The research closure still includes the separately review/native-pending original20 leaf914e through the two-prior consumer.

No proof execution, solver or census run, fixture run, compiler invocation, replay, archive access or ref action was performed for this packet.
