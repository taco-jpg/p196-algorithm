# Symbolic argument and dependency scope

This package has passed independent source review; canonical verification remains pending. It does not alter a fixed cohort.

Let Qs be the original row at b+s and Hs(k) its actual suffix carry. The independent offsets are b=0,80,160. Original bulk heads are Q34[0]=1 and Q35[0]=6; the accepted partial-edge projection transports only the exterior ports and retains the actual source suffix normalization.

For the clock0 edge35, the original left inlet is1. With source [6,a,z], target [13,A,3] and actual depth3 inlet c, the coordinate equations are:
- 7+(6+(a+(z+c)/10)/10)%10=13;
- a%10+(a+(z+c)/10)%10=A;
- (z+a/10)%10+(z+c)%10=3.

The first forces (a+(z+c)/10)/10=0. The other two, under A8/17 and binary actual c, give exactly:
- A8, a4,z1,c1;
- A17,a8,z11,c1.
The possible z9,c1 wrap emits9 rather than3 and is explicitly handled.

For A8, actual35 is [6,4,1]. The clock1 edge34 with source [1,p,q] has target second4, which forces p3/12. Its target third is a nonnegative low digit plus (p+(q+c)/10)%10. That high digit is3/4 for p3, or2/3 for p12; it cannot produce target third1.

For A17, actual35 is [6,8,11], with actual H35(3)=1. Its phase34 predecessor first has p7/16 and then q4/13. The target fourth is a low digit below10 plus (q+(r+c)/10)%10. This gives Q35[3]<=14. In the SAME actual35 depth-four edge, the observed target third3 again enforces (Q35[3]+H35(4))/10=1. If Q35[3]=9, the inlet is1 and the target fourth is0. Otherwise Q35[3] is10..14 and the fourth output is at most10.

Every depth3/4 inlet is the actual normalization of the original source suffix. No free equality between different depths, rows or offsets is assumed. The five structural private helpers are exact copies from reviewed8cea, but that pending module is not imported: the source depends only on accepted foundation modules. No census, constructor, solver, compiler or replay was run.
