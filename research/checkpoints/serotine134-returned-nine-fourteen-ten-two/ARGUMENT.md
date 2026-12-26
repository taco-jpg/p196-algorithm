# SAME returned [9,14,10,2]: partial necessary cover

Status: SYMBOLIC_ARGUMENT_ONLY_LEAN_FORMALIZATION_PENDING. No Lean source has yet been authored for this continuation. No exclusion, occurrence, realizability, or native acceptance is claimed.

## Scope 和 ownership

Issue505 comment8086362235 assigns this exact arm to R134, [9,14,1,11] to R126, 和 [9,14,1,2] to Root. Current Manager82 CURRENT52/state58 metadata has no exact [9,14,10,2], [4,17,4,11], or [2,8,12,5] supplier. This bounded metadata check is not an exhaustive source search.

The proposed cover retains the SAME Canonical (orbit 196 k) d W witness, 3<=k, 5<=W, actual predecessor times, full forward column equalities, 和 actual carries. The first two predecessor edges preserve W; the third predecessor has width W under nongrowth 和 W-1 under growth.

## Equations

For predecessor p of width L, low[i]=carry p i 和 high[i]=carry p (L-i), with listed arrays indexed0..4. A nongrowing cell x=p i satisfies x<=18, a,b<=1,
a=(x+lo)/10, hi=(x+b)/10,
output[i]+10*(a+hi)=2*x+lo+b,
where a=low[i+1], b=high[i+1].
For growth 和 0<i<L,
output[i]=(p i+low[i])%10+(p(i-1)+high[i])%10,
high[i]=(p i+high[i+1])/10.
These are the retained Foundation folded emission 和 carry equations.

## Edge1: reuse the reviewed public supplier

ReturnedNineFourteen.actual196_returned_nine_fourteen_incoming_profile at v=1,w=0 excludes its growing alternative, which requires w=1. The SAME actual row at k-1 therefore has width W:
prefix [4,17,4,11], low [0,0,1,0,1], high [0,1,0,1,0].
The whole nextColumns equality is retained. The supplier remains source-only/native-pending at this checkpoint; specialization adds no acceptance credit.

## Edge2: output [4,17,4,11]

Growth would force predecessor outer13 和 low1=1, hence output1<=9+(13+high1)%10<=13, contradicting17.

The nongrowing cells force:
output0=4 -> p0=2, low1=high1=0;
output1=17 -> p1=8, low2=0, high2=1;
output2=4 -> p2=12, low3=1, high3=0;
output3=11 -> p3=5, low4=high4=0.

For the last cell, high3=0 gives p3+high4<10. The p3=9 case would give21=19+high4. Otherwise low4=0 和 2*p3+high4=10, forcing p3=5/high4=0.

Thus the SAME row at k-2 has width W:
prefix [2,8,12,5], low [0,0,0,1,0], high [0,0,1,0,0].
Corrected FourSeventeen covers fourth9 or14, not this fourth11; only its common cell helpers can be reused directly.

## Edge3: output [2,8,12,5]

Nongrowth forces prefix [1,4,6,2], low [0,0,0,0,0], high [0,0,0,0,1].

For growth, outer2 forces p0=11/low1=1. Let b=high1,c=high2,e=high3,f=high4 be the actual carry bits. Output1=8 和 the backward equation force p1=6+9*b, low2=b. Output2=12 forces p2=6+9*c, low3=c. If c=0, output3 has summand(6+e)%10>=6, contradicting5. Hence c=1/p2=15. Output3=5 becomes5=(p3+1)%10+5+e, so e=0 和 (p3+1)%10=0. Since p3<=18, p3=9/low4=1. Finally0=(9+f)/10 forces f=0.

The growing profile is therefore:
prefix [11,6+9*b,15,9], low [0,1,b,1,1], high [1,b,1,0,0],
where b=carry p (L-1)<=1, not a free independently selected bit.

## Pending work

Edges2/3 remain symbolic, with no Lean/native verification. The future actual-row construction must retain every canonical witness, time/width equality, whole-column join 和 carry coordinate. There is no contradiction at this checkpoint. No deeper branch is asserted. The requested three-unused-binder compile-repair peer 和 subsequent native controls take priority.
