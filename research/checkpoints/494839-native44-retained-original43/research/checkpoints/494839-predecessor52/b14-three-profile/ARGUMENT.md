# Same physical rows and carries

For actual45[9,7,7,12], HeadProfile givesH45(4)=0. With v=Q45[4],r=H45(5), actual45 yields y46=(v+1)%10+(v+r)%10, while(v+r)/10=0 和 B14 history y46∈{2,11}. Hence(v,r)=(0,1) or(5,0).

F has43[11,12,14,12,12]/H43(5)=1, hence44[3,6,10,6,6]. Letu=Q44[5],d=H44(6),k=(u+d)/10=H44(5)<=1. Moving44 givesv=u%10+(6+k)%10>=6, contradicting the common cases.

E has43[11,12,10,7,7]/H43(5)=1, hence44[3,6,1,15,15]. Original42 inverse forces fifth2/11, bounding SAME43 sixths<=12. Putq=H43(6),u=Q44[5],d=H44(6),k=H44(5). Actual equations(s+q)/10=1,u=s%10+(s+q)%10,k=(u+d)/10,v=(u+1)%10+(15+k)%10 force s9,q1,u9,d0,k0,v5,r0. Actual44.take6=[3,6,1,15,15,9] hasL44(6)=1,H44(6)=0, while target45 H45(5)=0. Accepted MovingNineTail atdepth6 contradicts this SAME clock1/advance1 edge, including width6.

ThreeProfile reconstructs SAME43.take5 from the existing header 和 actual coordinates. FourCut removesA1; SixCut removesA3; TwelveCuts removesE/F. It copies B1/B2/C unchanged. No intermediate Six/Five profiles, arbitrary carry choices, period assumptions or survivor sufficiency are added. Original offsets0/80/160 remain independent.
