# Original16 prefix17,2,5 is incompatible with actual14/15

Status: complete source argument; independent full source review and Lean4.19 compilation/replay/axiom audit pending.

Let Q_s be the SAME original row at b+s and H_s(k) its actual omitted-suffix high carry, with b in{0,80,160}. Assume original capsB and Q16.take3=[17,2,5]. Existing accepted caps-width-six and bulk-head theorems supply sufficient width, Q14 head17 and Q15 head8. No carry is selected independently.

At actual15 the clock is0, advance is0, and the exterior low carry is0. Write its next two entries p,q and c=H15(3). Bounds p,q<=18,c<=1 hold by the original partial-edge projection. The three actual output equations are

    8+(8+(p+(q+c)/10)/10)%10=17,
    p%10+(p+(q+c)/10)%10=2,
    (q+p/10)%10+(q+c)%10=5.

The first two force p=11 and (q+c)/10=0. The last then forces q=2,c=0. In particular Q15.take3=[8,11,2] and H15(3)=0. The potential q=9 wrap produces9, not5, and is excluded by its actual equation.

At actual14 the clock is1, advance0 and exterior low carry0. Write the next two source entries r,v and d=H14(3). The second and third equations are

    (r+1)%10+(17+(r+(v+d)/10)/10)%10=11,
    (v+(r+1)/10)%10+(r+(v+d)/10)%10=2.

The first gives r=3 or12. For r=3 the third emission is at least3, impossible. For r=12 the third equation forces v=9,d=0. Thus the SAME Q14.take3=[17,12,9], H14(3)=0, and normalizing that actual prefix from its exterior carry gives lowCarry14(3)=1.

Apply accepted StationaryNineTail.stationary_nine_tail_impossible to the full actual edge14->15 with t=b+14,u=b+15,d=3. Its source coefficient is9, source low carry1, source high carry0, and target high carry0. Every hypothesis concerns the original cap rows. The theorem gives False.

This eliminates the (2,5) first pair in the newly derived originalA1 phase16 domains. It does not exclude all A1, all W20 constructions, or the ordinary196 trajectory. No cropped witness is substituted for the full-edge hypothesis.
