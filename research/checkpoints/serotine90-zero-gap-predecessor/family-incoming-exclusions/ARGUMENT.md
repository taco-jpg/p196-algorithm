# Incoming-history obstruction research

Status: complete odd Lean source and independent algebra for the even branch; original native acceptance pending. Original decimal196 remains unresolved.

## Existing results and exact diagnostic
The first-three-column history is already accepted in Entry candidate683b616a1d3166c87ac34bfbdb1424f6d38560de/run51764129055/source4713bdc0e9426c9aa9152440eb83decdb8c36d95. Use it directly; do not reprove those endpoints.
The complete five-layer spatial familyef7a8cc93d17689a6b401b0bfd616895daa65645 is source-reviewed/native-pending.

A projection of the first two EXISTING nine edges in saved graphdd877c373be4bec345da53705f58d1cc27038f2e gives:
1156 ->9322 ->106/1642: earliest prefix[10,1,9,0].
2692 ->8554/10090: earliest first3[10,1,18].
1924 ->8554/10090: earliest first3[10,10,18], fourth0or9.
388 has no first nine edge.
Actual projectionbfe88a7e83e6d16ba25146d85ec3a4fb4cb130bd preserves all selected existing edges. No inverse census, graph expansion, forward orbit or new state enumeration was run. This diagnostic is not a DP-completeness proof.
The two base families and one insertion each retain row residues[8,7,5,1,2,4]mod9 and all0mod11, so those elementary residues do not exclude them.

## Actual scalar equations and correction
Write l_i=carry a i and h_i=carry a(L-i) for one admissible source, each in{0,1}. With0<=a_i<=18:
l_(i+1)=floor((a_i+l_i)/10),
h_i=floor((a_i+h_(i+1))/10).
For a nongrowth output q:
q_i+10*(l_(i+1)+h_i)=2*a_i+l_i+h_(i+1).
For growth:
q_0+10*l_1=a_0+1;
q_i+10*(l_(i+1)+h_(i-1))=a_i+a_(i-1)+l_i+h_i fori>=1.
The PREVIOUS high cut h_(i-1) belongs in the last denominator. Initial root intermediate uniqueness claims used a shifted high index and are withdrawn. The corrected arguments preserve all shared-cut alternatives; source writers independently checked both clocks.

## Odd branch: complete source
Sourcece6f191fca8b86317b484014bb20dd2b6c3ddf10 (17,622B), moduleZeroGapTenTenEighteenAncestryExclusion, soleFoundation, one endpoint ten_ten_eighteen_zero_or_nine_has_no_four_predecessors.
Five supplied rows/variable widths and four complete finite nextColumns joins end in[10,10,18,0or9]; no clocks are assumed. The conclusion isFalse.
For fourth9, predecessors are forcedNG:
[10,10,18,9] <- [5,5,9,4] <- [2,12,14,1] <- [1,6,7,0],
and the last prefix has no incoming predecessor.
For fourth0, the first predecessor is[5,5,9,0], which has no incoming predecessor.
The G-branch reductions retain BOTH source second0/9 and third9/18 for559*, and second5/14 and third2/11 for167*. Their actual delayed-digit bounds rule out the requested fourth0/4. No unsupported uniqueness remains.
Preserved earlier sourcepartialee0cfefd357bc53e1fe37dcfae6de834b9af6946 and derivation0e09a5de42657154a028de7851e389e78161d435. Independent complete-source review and original native verification pending.

## Even branch: seven-edge argument, complete source being written
Target[10,1,9,0] has onlyNG predecessors[5,0,9,10] or[5,0,14,9].
Those have onlyNG predecessors among[2,10,4,5],[2,10,9,4],[2,10,6,9],[2,10,6,14].
Their NG branches lead to[1,5,2,2],[1,5,4,12],[1,5,3,4],[1,5,3,7], each with no incoming predecessor.
The sole remaining growth family into21094 retains ALL eight prefixes[11,{8,17},{1,10},{3,12}].
Their NG predecessors either begin[5,18] or[5,14,0], both impossible as outputs, or are[5,14,4,11or16].
The surviving branch is forcedNG to[2,17,1,15or18], then forcedNG to[1,8,10,17or18], then has no incoming predecessor. The safe G fourth-output bound in the last case is13, not the earlier estimate12.
Current_gaps independently checked this complete shared-port tree. The corrected proposed theorem needs SEVEN supplied edges/eight SAME rows, source widths>=4, not five edges. No actual196 membership is claimed.

## Physical composition to formalize after deduplication
For final[18,0,9,9], accepted Entry supplies four NG edges and the first3 prefixes:
[1,2,10] ->[2,5,0] ->[4,10,1] ->[9,0,4] ->[18,0,9].
Only the new fourth-coordinate constraints need proof:
backwards fourth values9or14; then9or14or17; then9or14or17or18; then4or6or8or9.
For an actual predecessor of the earliest[1,2,10,*], nongrowth is impossible. The corrected growth equations then give either first3[10,1,18], first4[10,1,9,0], or first4[10,10,18,0or9].
The first alternative is excluded by separately reviewed TenOneEighteenbe2c8f, native pending. The remaining alternatives are the new four- and seven-history source tasks.
This gives a precise proposed TWELVE-edge supplied-history exclusion of final[18,0,9,9]. The physical classification and complete composition are not yet Lean-verified. Once verified and applied to genuine canonical predecessors, it would eliminate the regular-r6 actual growth-predecessor subcase. The separate nongrowth-predecessor subcase remains; NGcollisiond7b demonstrates compatible physical future there.
No global196 result or whole-DP exclusion is asserted before these obligations are proved.
