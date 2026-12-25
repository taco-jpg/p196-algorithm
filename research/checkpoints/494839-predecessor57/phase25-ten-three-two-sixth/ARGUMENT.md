# Original25 fifth2: sixth predecessors and width

Status: complete Lean source; native acceptance pending.

Original25[8,12,10,3,2] implies its four-prefix[8,12,10,3]. Reviewed sourceff4a gives the SAME24 five-prefix[14,3,18,1,2], SAME23 five-prefix[16,11,8,10,10], H23(5)=1.

The actual24 depth6 moving output for fifth25=2 is x%10+(2+(x+c)/10)%10=2, with x<=18 and genuine c<=1. This forces sixth24=0. The actual23 depth6 stationary output then gives (v+1)%10+(v+c)%10=0. Its genuine H23(5)=1 recurrence forces sixth23=9,H23(6)=1.

Accepted caps_width_six gives width>=6. If width=6, the sixth24 zero is its actual tail. Accepted caps_scalar_tail equates it to scalar(b+24), which is nonzero at each offset0/80/160 (values8/14/2). Thus width>=7; no added width premise is used.

Six private structural helpers are exact ff4a copies. Two scalar lemmas and the public actual-row consumer are new. No full history or P196 exclusion is claimed.
