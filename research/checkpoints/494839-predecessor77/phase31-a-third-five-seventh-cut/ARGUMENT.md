# Original A3 R5 seventh5 cut

Status: SOURCE_COMPLETE_INDEPENDENT_REVIEW_PENDING; uncompiled 和 unreplayed.

## Original domain 和 conclusion

Premises are original capsB width rows=true, independent b=0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6], actual25.take5=[8,12,10,5,11], 和 actual23 seventh5. Write Q(s)=rows.getD(b+s,[]) 和 H(s,j)=highCarry(b+s,Q(s),j).

The first endpoint excludes actual27 seventh5. The second removes precisely (14,0,8,18,1,17,11,0,3,5) from the prior seven R5 tuples. Tuple order is (Q21[7],H21(8),Q22[7],Q23[7],H23(8),Q24[7],Q25[6],H25(7),Q26[6],Q27[6]). It preserves genuine width>=10 和 H26(6)=0. Thus actual23 eighth18 requires H25(7)=1 in this domain. The six alternatives are necessary histories; their realizability is not asserted.

## Reused exact public contracts

The previous R5 refinement supplies width>=10. The Remaining API supplies two paired actual23--26 histories; actual23 seventh5 selects actual26 sixth2. The AForwardSixth API then gives actual27 sixth5/H27(6)=0, actual28 sixth10, 和 actual29 fifth4. The Earlier API gives actual29 first four [17,11,12,11] 和 actual H30(5)=1. These four calls use explicit direct imports. All four research dependencies remain canonical-pending.

## Contradiction on the same actual27--30 rows

Assume Q27[6]=5. The original27 depth6 edge with prefix [14,13,6,4,6,5] 和 H27(6)=0 gives Q28.take6=[9,7,13,8,12,10].

Set c=H27(7), U=Q28[6], d=H28(7), F=Q29[5], e=H29(6), G=Q30[5], f=H30(6). Original caps edges separately prove c,d,e,f<=1.

1. Stationary27 depth7 has low carry0 into column7:
   5%10+(5+c)%10=U, hence U=10+c.
2. Moving28 depth7 crops seven source coefficients to six target coefficients. Its low carry into column7 is1, while source sixth10 remains in the high summand:
   (U+1)%10+(10+(U+d)/10)%10=F.
   Since U=10+c 和 c,d<=1, the actual quotient is1. Thus F=2+c.
3. Stationary29 depth6 uses actual prefix [17,11,12,11,4], whose low carry into column6 is0:
   F%10+(F+e)%10=G. Therefore G<=7.
4. The same original30 high-carry recurrence at index5 和 H30(5)=1 give (G+f)/10=1. But G+f<=8, a contradiction.

The single new scalar lemma receives exactly these four equations 和 four actual bit bounds. It preserves all modulo crossings; it neither identifies carries across edges nor assumes a selected suffix bit.

## Physical adapter 和 retained branches

Actual row lengths come from caps_head_data. Width>=10 precedes every depth6/7 edge. take_succ_getD extends only an actual prefix with its own next coefficient, using explicit strict length bounds. The adapter uses original27 depths6/7, moving28 depth7->6, stationary29 depth6 和 actual30 depth6. The target30 coefficient is normalized from take6.getD5 to full Q30.getD5 before the actual30 high_carry_step is used.

The second endpoint calls the complete previous seven-case theorem, preserves its width 和 H26(6) fields, 和 passes all unaffected tuples verbatim. Only the tuple whose final actual27 coefficient is5 is rejected. No extra H26(7), H27(7), H28(7), H29(6) or H30(6) value is imposed. No whole-R5 or whole-A3 exclusion is claimed.

## Source provenance 和 limits

Six complete helpers match source5a8eb1a93eeb43c262eca8586dcabfc6bea2dd8c byte-for-byte. There are nine declarations: six copied helpers, one new scalar, 和 two public adapters. All seven imports have exact source pins. Source scanning found no sorry, axiom, by_contra or native_decide; that scan is not elaboration.

No compiler, replay, endpoint audit, fixture, solver, census, archive acquisition, cache/ledger write or ref mutation was performed. Native acceptance remains pending.
