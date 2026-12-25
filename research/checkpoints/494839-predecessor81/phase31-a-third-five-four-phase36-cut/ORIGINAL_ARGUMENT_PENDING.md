# R5 seventh4 to original36 fifth15: candidate obstruction

Status: exact-row manual argument; complete Lean adapter and independent review pending. No enumeration or native result is claimed.

The reviewed d6fb494bbf9c5458c0b001711dc767c68646d296 seventh4 history supplies width10, H27(7)=0, Q28.take7=[9,7,13,8,12,10,8], Q29.take6=[17,11,12,11,4,9], H29(6)=0 and Q30 sixth18. Original30 has prefix[15,4,6,3,9] and H30(5)=1.

Original30 is stationary clock1. It gives Q31 sixth8, not the rejected aligned-clock0 result. Its low carry into seventh1 and source sixth18 give Q31 seventh>=8.

Original31 clock0 and low carry into sixth1 give Q32 sixth17/18, paired with H31(6)=0/1. Its low carry into seventh is0. Original32 moving with five-prefix[18,1,2,0,7] gives Q33 fifth15/16. Original33 clock0 gives Q34 fifth10/11/12/13. Original34 stationary clock1, four-prefix[1,7,4,15], low carry1 and H34(4)=1 give Q35 fifth7/8/9/10.

Assume actual Q36 fifth15. The actual clock0 original35 equation with low carry1 forces Q35 fifth7 and H35(5)=0. Backward substitution forces Q34 fifth10, Q33 fifth15/H33(5)=0, Q32 sixth17 and H31(6)=0.

Let W=Q32 seventh. Its moving output is Q33 sixth=(W+1)%10+(17+(W+H32(7))/10)%10. H33(5)=0 bounds that output by9. W<=18 and actual H32(7)<=1 permit only W=0,1,9,10, retaining both coefficient9 crossings.

But H31(6)=0 bounds Q31 seventh+H31(7)<10. The original31 next output has low carry0, so W=2*(Q31 seventh)+H31(7). Thus Q31 seventh<=5, contradicting the actual30 lower bound>=8.

The proposed conclusion is Q36 fifth!=15 under the existing seventh27=4 A3R5 premises. It is not an unconditional wholeA3 cut. Every low carry and actual high-carry recurrence must be connected to the same literal original prefixes in the complete adapter. No H26 bit is selected.
