# Independent Q9 zero-carry gate review

## Decision 和 exact scope

PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED for source `45a7aada810b9bd07645d967bbfbff56f4ec96a8`, public audit `5568bc0e56b670124dc7f44c9430700e261fe7f4` (5/68/3), full audit `67cdeb859d7982939ad549ee69b86696642239c5` (313/2638/174), 和 API `920de8df5a74ea2df3ecee7f3b95fcb606bebdc1`. No candidate correction is requested.

This peer checks the actual physical implication 和 its exact imported interfaces. The independently reviewed Q9 parent `a21b445d2f477c6c1cb1427104c43940441ccd92` is reused. The new source does not strengthen its assumptions, select an exit, construct a word, or provide an actual196 exclusion. All results remain uncompiled.

## The physical implication

Write alpha_X(t)=carry X t 和 beta_X(t)=carry X (W-t). Each real nongrowing cell has

  lo=(X+alpha)/10,
  beta=(X+inner)/10,
  Y+10(lo+beta)=2X+alpha+inner,

with the literal source cap18 和 all four actual carry bounds. The defining carry owner is DecimalDigits; Foundation's reflected transition uses the same physical alignment after L-1-i=L-(i+1).

For output0 和 reflected inlet0, the reflected recurrence gives X+inner<=9. If X+alpha<10, lo=0 和 the emission gives X=alpha=inner=0. If X+alpha>=10, the binary alpha 和 previous bound give X=9, alpha=1, inner=0 和 lo=1; emission would say10=19. Thus this case is impossible. This is a symbolic argument on the full true cell, without a finite row enumeration.

At the Q9 departure position s, the ordinary V inlet is1. The emission

  9+10(alpha_V(s+1)+beta_V(s))=2V(s)+1+beta_V(s+1)

forces beta_V(s+1)=0 by parity 和 its binary bound. The existing Q9 parent supplies Q(s+1)=0. Applying the zero-output implication to the actual next V cell forces V(s+1)=0 和 all its input/output ordinary 和 inner reflected cuts0. The current V ordinary quotient then gives V(s)<=8, its reflected quotient gives beta_V(s)=0, 和 emission gives V(s)=4.

The SAME current U cell has output4 和 ordinary inlet0. Its binary inner reflected cut is0 by parity. Its next output is the just-proved SAME V(s+1)=0, so the zero-output implication gives U(s+1)=0 和 its corresponding cuts0. The current equations then give beta_U(s)=0 和 U(s)=2.

The order of these implications matters: the next V coefficient is derived before the next U cell uses it. The source follows that order exactly.

## Room, reflection 和 the same witnesses

For the original positive walk count, s=i+2*count. The prior NineDepartureRestriction provides the SAME exit j=s+1. Its existing j<W gives s+1<W before the following-cell maps are applied. Outgoing cuts at s+2 are legitimate at the endpoint; the proof neither assumes nor needs s+2<W.

The last state 和 middle come from the original walk(count-1), not a new existential history. Count positivity justifies the precise natural-subtraction equalities placing them at s-2 和 s-1. The saved middle is retained in full.

The parent Q9 record already forces the previous Q coefficient to8. Hence the original Q17 middle branch is inconsistent. In the actual Q8 middle,

  beta_V(s)=n,
  beta_U(s)=(m+n)%2,
  m<=1.

The physical implication above yields both reflected cuts0. Therefore n=0 和 then m=0. Only these original witnesses are rewritten; the full old state 和 middle remain in the result. The 19-field gate contains the complete NineDepartureExitData, the two complete prior phase records, U(s)=2, V(s)=4, next U/V coefficients0, 和 all stated true zero cuts. It introduces no value for the additional Q inner reflected cut at W-(s+2).

## Contract preservation 和 original history supply

The generic theorem copies the parent's24 binders literally 和 returns the complete parent result first. Its new necessary restriction is universal over the supplied count, SAME walk 和 SAME j.

The history theorem likewise preserves the parent's17 raw inputs: four widths, twelve row functions, one EightSeventeenOlderData record. Its conclusion contains the entire earlier result before the new conditional gate. The source follows old.1.1.1 through the literal OlderData 和 CarryData definitions to the16-field EightEntrySystem. This supplies the SAME admissible U/V rows, actual terminal zero carries 和 complete nongrowing maps.

The existing parent center bound3+k<=W/2 with k>=6 gives3+k<W internally. No additional age, width, center, canonicality, membership or exit assumption is introduced. The raw theorem itself has no FirstGReturn/PostReturn premise; such an ambient actual-history record is not part of this contract.

## API, proof-source 和 custody checks

The saved independent checker closes 2,049/2,049 source/DATA comparisons. It independently verifies exact own contracts 和 predicate bodies, both unchanged parent headers 和 whole results, all308 inherited audit assertions,43 directly held source-owner contracts, five Foundation owner spans, both directions of the finite audit insertion, the namespace/import boundaries, original author member custody, 和 source-level physical joins. The author's1,330/1,330 report is separately reproduced byte-for-byte.

Public5/68/3 和 full313/2638/174 counts are exact. Predicate-body totals include the inherited SameIncomingDigits structure projection audit, in addition to rfl bodies. Source-local axiom queries are properly inside the declaring namespace; the imported full audit queries the qualified declarations. These are audit expressions, not measured Lean axiom outputs.

One reviewer-only correction is preserved: two inherited assertions begin with an example keyword followed by a newline 和 indentation. Reconstructing that prefix with one space produced two false comparison failures. The corrected checker compares the original source spans at their exact offsets. No candidate byte changed.

## Exact remaining obligation

The new gate narrows a Q9 departure to the SAME last phase(0,0), with the physical U2/V4 to U0/V0 continuation 和 all correlated cuts. It does not prove that complete gate unreachable from the retained initial phase, chronology, full guard, or center.

To exclude the Q9 mode, a further theorem would have to establish incompatibility of that complete SAME gate with the already supplied history. It cannot be replaced by assuming that the label(0,0) is absent, nor inferred from the fact that the displayed initial phase differs. No such incompatibility or actual occurrence is proved here. The necessary zero gate therefore remains a restriction, not an exclusion.

No native, Lean, host, provider, ref or enumeration action occurred in this peer.
