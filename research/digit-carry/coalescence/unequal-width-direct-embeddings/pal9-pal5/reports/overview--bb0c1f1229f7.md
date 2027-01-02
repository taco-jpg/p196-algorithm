# Unequal-width Pal9(rank1) / Pal5(rank2) safe G/F component edge

All parameters k,n>=0 and both physical parities. Original f(a)=a+rev(a), no padded leading-zero operation. This is an actual adjacent-width finite component link with different family types, NOT an unbounded component yet.

Let u=[9,5,0,1,0,1] ++ [0,1,0,1]^k ++ [0,1,6,5,5,9,9] ++ 9^n and p=[5,2,0,1,1,0] ++ [0,1,1,0]^k ++ [0,1,4,3,7,9,9] ++ 9^n. Both half lengths K=13+4k+n. For short even width W=2K, take literal palindromes P,Q by reflecting u,p excluding their last digit. For short odd W=2K+1 take P,Q by reflecting the whole halves. Put A=10P, B=100Q. Then A has exact width W (leading9, units0), B exact width W+1 (leading5, last two zeros); both are nonpal. They are literal rank1 Pal9 and rank2 Pal5 respectively, no alternative digit normalization.

Short A folded ordinary source: [9,14,5,1,1,1] ++ 1^(4k) ++ [1,1,7,11,10,14,18] ++ 18^n. True center absent for W even, else raw center18. Long B folded ordinary source: [5,2,5,3,1,1] ++ 1^(4k) ++ [1,1,4,4,11,12,16] ++ 18^n, and one extra18 iff W odd (because rank2 palindrome reflection at the even terminal uses repeated last p9). Long center is raw18 iff W even, else absent. These raw formulas follow directly from q^A_i=u_i+u_(i−1) and q^B_i=p_i+p_(i−2), zero missing indices, true centered reflections.

Carry convention cut=(l,h). For q, l'=floor((q+l)/10), h=floor((q+h')/10). F emits 2q+l+h'−10(l'+h). For G write s_i=q−10l'+h and t_i=q+l'−10h. Ordinary emission is s_i+t_prev, head emission s_0 with true initial (l,h)=(0,1) and previous t=0. This is equivalent to original low normalized digit + delayed high digit because l=l_prev' and h=h_prev'. Exact starting G/F ports respectively01/00; head9 leads actual G on A, head5 actual F on B.

Six-column head exact common emission [10,4,10,6,2,2]. G carries: first q9 Opp01, q14 strict high (transition to10 because next low), q5 strict low then q1,1,1 strict low; end both low/high cuts00, G t_prev=1. F head q5 low, q2 low, q5 low, q3 low, q1,1 low; all cuts00. Every repeated low tile has q1 in both, emits [2,2,2,2], returns same ports00 and G delay1. The literal quotient digit lanes return too (u_prev=1, p_prevprev=1,p_prev=0).

Exact seven-column bridge source A [1,1,7,11,10,14,18], source B [1,1,4,4,11,12,16]. Output common [2,2,8,9,3,6,14]. The post-column G ports/delays:
00/1, 00/1, 01/7, 11/2, 11/1, 11/5, 11/9.
The post-column F ports:
00,00,00,01,11,11,11.
Check each by same equations above. Thus both high cuts11, G delay9, quotient final u9 and p last two9. Every high-stock q18 gives output18, preserves these full ports.

For short W even: A true even terminal matched11, G center digit t_last=9 (raw18); long B odd true central digit9 normalizes 18+1=19→9 (carry1), F emits raw18. For short W odd: A actual odd center digit9 normalizes likewise, G adds new ordinary pair t_last+9=18 with no center; B actual even extra q18 matches output18, closes matched11 with no center. Thus both actual outputs have exact same width W+1 and complete folded data
[10,4,10,6,2,2] ++ 2^(4k) ++ [2,2,8,9,3,6,14] ++ 18^n, plus true odd raw center18 if W even, or extra ordinary18 if W odd.

Nonpal safety: A and B positive nonpal by trailing zeros (also odd head raw). A actual G source q0=9 not exceptional11; B F has physical high column q11/12/16 (even n=0), so both first outputs nonpal. Their first outputs distinct because A G starts1 ends9, B F starts5 ends5. Same full folded raw outputs imply literal f²(A)=f²(B). Common folded head10 forces G not exceptional11, so common second nonpal. Hence actual width+1 safe connection in undirected component, with two independent arbitrary stock lengths. No assertion that the next member of either family is in this component.

Literal checker uses original BigInt decimal reversal, exact palindrome quotient construction and full folding, all 14 independent parameter cases through short1067/long1068/common1069. Analytic proof covers all k,n and both actual parities. The finite-state bridge finder was used only to identify a fixed seven-column bridge between the analytically fixed low and high ports; no additional cap/period/horizon scan. Its exact witness is fully given above, independent of search correctness.

## Verification
Independent root original-integer replay exact packet3733ac67e15e977adc63b034b3d4c11994dda4ec PASS14 max1069, expanded all k,n in0..15 both parities PASS512. Strict Lean4.19 trust0 native PASS; independent root strict Lean4.19 and official lean4checker PASS exact source5d63fcacf8aab58a6bc7fa6510a1797ebb235372, all 6 endpoints Acomplete/Bcomplete/actual_common/words_width/actual_existence/actual_width_edge standard axioms only propext, Classical.choice, Quot.sound. Imported exact providers MixedAncestorWalk b5d4cc6b4d553687f3d21d55dc433e5c3a3c8976, FoldedAliasHitTime 47bcc6c4c5095f670ff30669294b31403e02fd0d, NeutralSwitchNumeric 99ed879b5ea6a13608380753a88d0839555d5233, NeutralSwitchPhysicalBridge 6c85f3aa6f59694d5d144a4396cc9b1ac738a55c, NeutralSwitchOriginal31 f661782282ffc995d3b7112cd1fbf212b42a9a33. Formal theorem original Realizes for both raw families and generic positive actual width+1 safe edge; exact literal Pal9/Pal5 trailing quotient realization given separately in analytic/literal proof. No all-time or repeated width increase.
