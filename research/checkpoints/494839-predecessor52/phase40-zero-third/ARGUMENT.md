# Original38 through40 arithmetic

Write Q39=[10,a,z,...], c=H39(3). The actual39 clock-zero edge 和 actual40 second0 imply
0=(a+1)%10+(a+(z+c)/10)%10.
With a,z<=18 和 c<=1, this forces a=9 和(z+c)/10=1. The same edge gives x=Q40[2]=(z+1)%10+(z+c)%10.

Write Q38=[6,u,v,...], d=H38(3). Its actual target is Q39.take3=[10,9,z]. At38 clock1 和 advance0:
9=u%10+(6+(u+(v+d)/10)/10)%10,
z=(v+u/10)%10+(u+(v+d)/10)%10.
The first equation forces u=3 or12. The second gives z<=13. Equality13 forces u=3,v=9,d=1.

For9<=z<=13 和(z+c)/10=1, the actual40 third x is at most8. The z=9 case gives c=1,x=0. For z>=10 the equation becomes x+19=2z+c; equality x=8 forces z=13,c=1.

Thus x=8 forces the SAME38 prefix[6,3,9], actualH38(3)=1 和 actualH39(3)=1. The original38 left inlet0 gives actualL38(3)=0. The full original38-to39 edge, clock1, advance0 和 source third9 exactly satisfy StationaryNineTail.stationary_nine_tail_dual_impossible at depth3. No new tail induction is needed.

The final bound is necessary, not a construction. It may be reused to rule out actual40 third8/13/17 in later original-history inversions. All new source still requires actual Lean4.19 compilation, exact-object official replay 和 imported axiom audit. Existing actual ledger entries or source identities must not be fabricated.
