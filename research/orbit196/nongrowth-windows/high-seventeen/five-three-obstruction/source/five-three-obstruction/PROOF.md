# Exact one-four five/three obstruction and fourteen refinement

Status: SOURCE_ONLY_UNCOMPILED. The Lean files contain full proofs without placeholders; no native success is claimed yet.

The existing SAME older inlet at column i=13 has Mprev in {4,13}, low carries K/J/C/B=(1,0,1,0), reflected carries (0,1,1,0), and F_i in {5,14}. The retained future theorem already gives F_(i+1) in {2,3,11,12}.

For F_i=5 the exact current row is K/J/C/B=(7,15,10,2), with next low carries (0,1,1,0) and reflected carries (0,0,1,1). If F_(i+1)=3, the next row is (3,7,15,11), with following lows (0,0,1,1) and reflected carries (1,0,0,1). The growing M map gives M_i=3+9*backM_i, then M_(i+1)=9*backM_(i+1). Existing growing_next_bound_of_matched_previous at base0 yields K_(i+2)<=10.

The new Foundation-only full19 three_nongrowing_high_zero_zero_bound proves: at any interior index, three nongrowing maps K->J->C->B, K<=10, low carries(0,0,1), reflected carries(1,0,0) imply K=10,J<=1,C<=3,B<=8. The proof first derives J<=4 from C<=9, then K=10 and J<=1, and finally the stated small bounds. At our SAME index i+2, reflected B carry is1, forcing B>=9. This is the contradiction. No further future guard or zero-ray invocation is needed.

For F_i=14 the exact current row is (7,16,13,7), with next lows(0,1,1,0) and reflected carries(1,1,0,0). The existing growing bound at base3 gives K_next<=13. Existing three_nongrowing_outputs_from_small_high_pair immediately gives B_next<=2. Its next output F_next<=5; the retained candidate set leaves F_next=2 or3.

The new full30 high_seventeen_one_five_fourteen_refined returns both conditional refinements. Its strict i+2<N room is explicit; current original24 already derives N>=16. Only the interior M-to-K map is needed. Both original M predecessor phases remain, and no unrelated orbit/history premise is added.

A single new column15 computation on the held column14 data guided discovery. Its complete18992 rows are saved in the chunked DATA index, with672 exact linked predecessor states. Neither Lean statement assumes any enumerated row. The source proofs instead derive their exact ports from the admissible column equations and reuse existing full10/full21 theorems.
