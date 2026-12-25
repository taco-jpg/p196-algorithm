# Original34 seven-fifteen fourth bound

Independent source/API review passed at b66fcae05454b181aecf7e53245d491f8b3cc182. Compilation, official replay 和 endpoint audits remain pending.

Assume original caps, an independent b in {0,80,160}, 和 actual34.take3=[1,7,15]. The existing head theorem fixes actual32/33 heads to18/10. Original caps supplies width6, so all depth3/4/5 projections are within the SAME actual rows.

The stationary33 take3 equations force actual33.take3=[10,3,7] 和 actual H33(3)=1. The source-head equation gives zero depth1 high carry; its second equation fixes second33=3 和 depth2 high carry0. The third equation then gives third33=7 with its actual depth3 inlet1.

Write SAME32.take5=[18,p,q,r,s]. Its moving depth5 projection is SAME33.take4=[10,3,7,x]. Splitting the bounded actual high quotient at each required position yields p in {1,10}, q in {2,11}, 和 r in {5,14}. The last target coefficient is a low digit below10 plus a high digit at most6, so x<=15.

The SAME stationary33 depth4 edge has source [10,3,7,x] 和 target [1,7,15,u], with actual inlet c<=1. Its third equation forces (x+c)/10=1. Its fourth equation is u=x%10+(x+c)%10. The x=9,c=1 wrap gives u=9 和 is retained. Otherwise10<=x<=15, so u=2*x+c-20<=11.

All carries belong to their actual rows 和 depths. The depth3 inlet is not substituted for the depth4 inlet. Seven structural helpers are copied unchanged from8cea072e87bda9b8fcf9fdf75d7d395d15353615; that pending module is not imported. No compiler, replay, census, solver or constructor ran. This additive module follows frozen43; current fixed31 和 frozen43 remain unchanged.
