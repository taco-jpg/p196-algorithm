# Growing nine followed by a maximum nongrowing output

Status: Lean source drafted; author source check passed 85 checks with 9 findings. Native Lean compilation remains pending. This is a conditional local obstruction, with no actual196 occurrence or whole-case conclusion.

The public theorem is
`P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction.nongrowing_maximum_one_back_nine_impossible`.
Its full 16 arguments retain the admissibility of \(q,s\), the original whole SAME map \(q\to s\), strict room \(i+1<N\), \(q_i=9\), the reflected carry of \(q\) at \(i\) equal to one, the lower carry of \(q\) at \(i+1\) equal to zero, the nongrowth of \(s\), the current map \(s\to v\), 和
\[
v_i+18=2s_i.
\]

Let \(a=\operatorname{carry}(s,i)\), \(c=\operatorname{backCarry}(s,N+1,i+1)\), 和
\(w=\operatorname{carry}(s,i+1)+\operatorname{backCarry}(s,N+1,i)\).
The existing nongrowing balance gives
\[
v_i+10w=2s_i+a+c.
\]
Subtract the maximum relation over the integers:
\[
10w=18+a+c.
\]
Both \(a,c\) lie between zero 和 one. Thus \(18\le10w\le20\). Because \(w\) is integral, \(w=2\), so \(a+c=2\); the two upper bounds give \(a=c=1\).

Apply the existing full14 theorem
`GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible`
at index \(i+1\). Its previous coefficient is \(q_i=9\), previous reflected carry is one, current lower carry is zero, 和 reflected carry of \(s\) at \(i+1\) is \(c=1\). The contradiction follows with the original whole map 和 room.

The original fixed values \(s_i=16,v_i=14\) imply the new relation. The saved local data also contains \(s_i=17,v_i=16\) 和 \(s_i=11,v_i=4\). The data comparison is computational evidence of applicability only. When the next reflected carry is already recorded, the original full14 theorem can be applied directly; no additional ray proof is necessary.

The two balance helpers 和 the final stronger14 application are copied literally from the earlier source. The author check records six reversible declaration edits 和 a certificate over unbounded natural numbers. No finite scalar search, old proof replay, native call, or future guard was used.
