# Original36 eight-sixteen bounds

Independent source/API review passed at47aa56f7d31fda98444c181b6eac859a9cdc5530. Compilation, official replay 和 endpoint audits remain pending.

Under original caps 和 independent b in {0,80,160}, actual36.take3=[13,8,16] forces SAME35.take3=[6,4,8] 和 actual H35(3)=0. All prefixes below are projections of those same rows. Original width6 supplies every required depth3/4/5 crop.

For SAME34.take4=[1,p,q,r], the stationary34 edge to [6,4,8,x] gives p in {3,12}, q in {5,14}. The high contribution (q+H34(3))%10 is at least4, so fourth35 x>=4. The stationary35 depth4 edge then gives H35(3)=(x+c)/10=0 和 actual fourth36=2*x+c>=8. Its depth4 inlet c remains the actual H35(4), not an independent free choice.

If actual fourth36=15, the same equation gives fourth35=7 和 H35(4)=1. Write SAME34.take5=[1,p,q,r,s] 和 SAME35.take5=[6,4,8,7,w]. The five-coordinate stationary34 edge gives r in {2,11}; its high contribution to w is at most3 和 its low contribution is below10, hence w<=12. Equality w=12 forces r=2,s=9,H34(5)=1, while both p choices 和 both q choices remain retained.

The stationary35 depth5 edge has H35(4)=(w+c)/10=1, with c=H35(5). The coefficient9 wrap w=9,c=1 gives actual fifth36=9 和 remains possible. Otherwise10<=w<=12, so fifth36<=5. Equality5 forces w=12,c=1.

That equality uses SAME34 prefix [1,p,q,2,9], p in {3,12}, q in {5,14}. Its actual left inlet is0; direct normalization of this prefix gives L34(5)=0. Together with H34(5)=1 和 SAME35 H35(5)=1, the accepted stationary dual nine-tail theorem at depth5 contradicts the actual34->35 edge. Thus fifth36 is9 or at most4.

These are necessary coefficient restrictions. They remove the B-lane fifth values5 和14 under [13,8,16,15], but retain the C-lane candidate9. No full C exclusion, realization, new tail induction, solver or transition census is claimed.

Six structural helpers are exact credited copies of8cea072e87bda9b8fcf9fdf75d7d395d15353615; the caps edge projection is exact54dd4e79d2b09d9d1f30b504bf6f7209f4859aad. Neither pending module is imported. Current fixed31 和 frozen43 remain unchanged.
