# Direct 3-column nonstationary emitter obstruction

Exact T14 head5 temporal waveform from T14_terminal.py. This is separate from the stationary temporal path forest. A prospective nonstationary translating emitter would insert three columns per macro, with the left and right full chronological cut profiles both chosen from the 64 exact head5 ports. Initial and final raw labels need NOT be the same.

Such a block is impossible already in phases1–4, regardless of initial labels, terminal, safety, or later clocks.

Let its three raw columns at phase t be q0,q1,q2. At phase t, external left/right port tokens contain low carry l, high carry h, and (on G) delayed digit d. At head5 cut:

- t1 is F, both l=0 and h=1.
- t2 is G, l=0 and d=3+h.
- t3 is F, l=0 and h=0.
- t4 is G, l=0 and d=6+h.

Because the block right port at t2 and t4 has l=0 and delayed digit d as above, its last raw column must respectively be q2(t2)=3 and q2(t4)=6: the emitted right digit satisfies (q2+h)%10=d, and low-out0 excludes raw13/16.

At F phase3, right h=0 and low-out0, the output q2(t4)=6 forces q2(t3)=3 and its low-in carry0. (All values are 0..18; direct single-cell formula.)

At G phase2, q2(t2)=3 produces q2(t3)=3. Its low digit is 3+low-in, and the previous column high digit is nonnegative; both extra contributions must be zero. Thus low-in to q2 is0 and previous high digit0. The rightward q2 strict-low cell forces high-out to previous column0, so the previous q1(t2) is 0 or10; low-out0 excludes10. Hence q1(t2)=0.

At F phase1, q2 output3, right high1, low-out0 force q2(t1)=1 with low-in0. The previous q1(t1) therefore has high-in-from-right0 and low-out0. Its F output q1(t2)=0 then forces q1(t1)=0 and low-in0.

But q1(t1)=0 forces high carry into the first column q0 from the right to be0. The left external head port at t1 requires outgoing high1, so q0(t1)>=10. Its low-out carry must be1, contradicting the forced low-in0 of q1(t1).

Thus there is no direct three-column chronological emitter block between these head ports, without any cap/period enumeration. Analytic exact local scope only: other head profiles, movable cuts, larger emitting collars, and arbitrary nonstationary bodies remain open. No all-time Lychrel proof.
