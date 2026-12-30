# Original16 [17,11,14,1] — preliminary whole-prefix exclusion

Status: mathematical argument saved before Lean formalization. No native acceptance or P196 verdict.

Premises are only original capsB width rows=true, independent b=0/80/160, Q16.take4=[17,11,14,1]. All Qs are rows.getD(b+s)[] and every Hs(k) is the original highCarry(b+s)Qs k. Keep the actual scalar240 cycle, same full rows and true239-to0 edge.

Clock0 inverse15: Q15.take4=[8,15,16,10], H15(4)=0. Actual14 second is7/16 from output15; the reviewed source849c original14 second lower bound selects16. Its next output16 forces third18. Output10 then forces fourth1 or10.

Clock0 inverse13 with head8/low1: target14 head17,second16,third18 forces Q13 second8,third9,H13(3)=0. Target14 fourth1 gives Q13 fourth0/H13(4)=1. Target14 fourth10 gives Q13 fourth5/H13(4)=0. Retain these exact pairs.

On actual12 moving edge, source head3/low0, target13 first three[8,8,9] force source second5/14,third3/12,fourth6/15. The fourth target equals (s+(r+l)/10)%10+(r+(s+c)/10)%10, with r in{6,15}, l<=1,c<=1,s<=18. This expression is at least5, so the Q13 fourth0 branch is impossible. Equality5 forces r=15,s=9,c=0: for r6 the high digit is at least6; for r15 the high digit is5+(s+c)/10, so quotient0 and (s+1)%10=0 give s9,c0.

Thus Q12 fourth15,fifth9. L12(5)=1, H12(5)=0; target H13(4)=0 from the correlated surviving pair. Apply accepted MovingNineTail.moving_nine_tail_impossible to the SAME edge12, depth5 and target depth4. Width6 comes from accepted caps_width_six.

Required Lean work: full scalar inverse15; actual14 second/third/fourth adapter; paired original13 fourth history; original12 depth5 lower-bound/corner adapter; public original16 contradiction. Reuse exact structural helpers and the actual14 lower-bound API. Do not replace target carry by a cropped-prefix carry. Root owns this direction; frontier owns complementary [17,2,14,1,12].
