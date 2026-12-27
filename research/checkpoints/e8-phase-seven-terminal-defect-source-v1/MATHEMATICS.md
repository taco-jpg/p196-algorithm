# Phase-seven terminal defect: exact necessary profile

Status: SOURCE ONLY, UNCOMPILED. Four proposed endpoints, one new module. Direct imports are the already accepted LocalColumns 和 EvenTerminalBoundary modules; their complete recursive original-input closure has 101 records. No pending source provider is imported.

## Actual coordinates

Let w=(R 0).length>0 和 N=8+w, for the SAME witness ReturningRightCaps (304*k) R with k>0. Write A_u(j), L_u(j), H_u(j) for the coefficient 和 the actual forward/reverse scans of fullRow k R u. The high scan H_u(j) includes coefficient j. Every complete source row has length N.

Set a=A_7(N-1), l=L_7(N-1), e=L_7(N), q=A_8(N-2), r=L_8(N-2). Set d_u=A_u(N-1), l_u=L_u(N-1). In the source, lastCell, lastLow, endLow, penultimateCell, penultimateLow are exactly these coordinates; none is an independently chosen inlet.

Phase seven has target-left crop one. Phases six, eight, nine 和 ten have zero target-left crop. Complete high exits at phases seven, eight 和 nine are zero. The literal phase-ten terminal has lowHead0=[0], highIn=1, targetRight=[5]. These are the exact accepted f846 literal-frame fields through Adapter.tableFrame 和 Rotation.rightFrameAt.

## Phases seven through ten

The actual forward recurrence gives e=(a+l)/10. The phase-seven interior column at source index N-1 is cropped to target N-2, giving q=(a+l)%10+a%10.

The raw column at index N is outside the interior rule. Reading the complete phase-seven frameWindow equality using the accepted zip-prefix terminal lemma gives d_8=10+e. The phase-eight terminal equality is 1=(d_8+l_8)/10+d_8%10. Actual bit bounds then force e=0 和 d_8=10, hence q=2*a+l.

The phase-eight forward recurrence gives l_8=(q+r)/10. Its last interior equation uses H_8(N-1)=d_8/10, yielding d_9=(q+r)/10+(q+1)%10. The complete odd-nine raw terminal gives (d_9+l_9)/10=0, while its last interior equation gives d_10=(d_9+l_9)%10+d_9%10.

The phase-ten literal-five terminal is
5=(d_10+l_10)/10+(d_10+1)%10.
The scalar proof separates the ranges below nine, exactly nine, 和 above nine. It derives d_10 in {4,13}, then (d_9,l_9) in {(2,0),(6,1)}, then q in {1,10,5,14}. Since q=2*a+l with l a bit, the intermediate necessary triples (a,l,q) are
(0,1,1), (5,0,10), (2,1,5), (7,0,14).

These are symbolic arithmetic lemmas with ordinary omega proofs. No finite-search output or generated census is a proof supplier.

## The phase-six improvement

The accepted even-six terminal is also literal five with highIn=1. Its last coefficient is therefore 4 or 13. The first remainder in the actual last even-six interior equation is at least three: for d_6=4 it is 4 or 5; for d_6=13 it is 3 or 4. The other remainder is nonnegative. Consequently a=A_7(N-1)>=3.

This eliminates exactly the intermediate a=0 和 a=2 alternatives. The primary endpoint is:

- L_7(N)=0;
- L_7(N-1)=0;
- A_8(N-1)=10;
- either A_7(N-1)=5 和 A_8(N-2)=10, or A_7(N-1)=7 和 A_8(N-2)=14.

This statement holds for every positive width. It is a necessary projection, with no assertion that either branch is realized by a complete return.

## Width distinction 和 the bulk boundary

For w>=2, i=w-1 satisfies 1<=i<w 和 8+i=N-1. The second endpoint identifies this exact internal coordinate as a phase-seven non-nine defect with value five or seven.

For w=1, q=A_8(7) is a bulk coordinate. The accepted FrontierZeroCycle.eightEven list is [0,16,5,8,3,11,14,9]. Rotation at phase eight is a left rotation by one, so word 8 at index seven is zero. The accepted append_get_left lemma transfers that exact bulk value to fullRow. Thus q=0, contradicting q in {10,14}. A fourth endpoint records this width-one consequence. It does not claim new accepted credit for already settled small-width exclusions.

## Conditional interval restriction

For a supplied nonempty all-eighteen interval A_8(8+r+i)=18 for i<n with r+n<w, the third endpoint proves r+n+1<w. If the stronger margin failed, the interval's final coordinate would be N-2, contradicting q=10 or14.

No interval occurrence is inferred. In widths covered by the accepted Phase8 suffix theorem, part of this margin consequence was already implied by its terminal suffix; the new primary content is the exact phase-seven value/carry correlation 和 positive-width scope.

## Remaining gap

This profile places the required non-nine defect at the right end. It does not force a phase-eight all-eighteen interval elsewhere, extend a strict-interior NineInterval theorem to the cap boundary, or rule out every width>=2 return.

Both surviving branches satisfy the displayed terminal scalar equations. For (a,l,q)=(5,0,10), choose e=0,r=0,d_8=10,l_8=1,d_9=2,l_9=0,d_10=4,l_10=0. For (7,0,14), choose e=0,r=0,d_8=10,l_8=1,d_9=6,l_9=1,d_10=13,l_10=0. These are two hand-written scalar assignments, not actual-row or cap-return witnesses. Eliminating either requires an additional constraint from its omitted neighboring columns or earlier/later actual edges.

## Subsumption 和 custody

The current Core source 95487bd153576f461b6799a2f2f45dd1dacfe88c supplies phase-eight-through-eleven adjacent-column relations 和 projected loops, not this phase-seven terminal profile. The accepted Phase8 source 6cab65afc6218b8cedcccff80d36b07720bf2c77 assumes width at least four for its suffix alternatives 和 has no phase-seven/carry conclusion. The pending PhaseSevenDefect source 479c1bfdca81acefda9a4986d8426b72540d01c9 gives an existential internal non-nine defect through the full-cap composition; no such pending provider is used here.

The canonical ROOT129 WidthFourFrames file is a different source revision from the accepted original record. It was not used as accepted authority. The full exact accepted blob f846c0786ad091e9ccf95b5d0454a0ee880b93fb was separately read, matched to the original record SHA256 99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911, 和 supplies all literal fields in this packet.

All original 101 record dictionaries are preserved completely. No accepted object, compiler result, imported axiom result, original archive, or actual-return witness was created by this source-authoring unit.
