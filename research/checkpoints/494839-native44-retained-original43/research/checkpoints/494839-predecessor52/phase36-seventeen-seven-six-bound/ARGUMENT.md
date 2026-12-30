# Fifth bounds behind the original36 seventeen-seven-six prefix

Status: SOURCE_REVIEWED_UNCOMPILED_UNREPLAYED.

Under actual35.take4=[6,8,13,12], the SAME34 projected four-cell edge forces prefix[1,p7/16,q6/15,r6/15]. At depth5 the high addend (r+(s+c)/10)%10 is<=7, and the low digit is<10. Thus the actual35 fifth w<=16. Both ports are actual projections of the original rows; no independently chosen carry is introduced.

Under actual36.take4=[13,17,7,6], the original35 three-cell inverse gives[6,8,13] and actualH35(3)=1. Its four-cell inverse then fixes fourth35=12 and actualH35(4)=1, so the first endpoint applies. At depth5, the fourth output6 forces(w+c)/10=1. The valid w9,c1 wrap emits0. Otherwise w>=10 and the fifth36 output is(w-9)+(w+c-10)<=14. In particular actual36 fifth18 is excluded under this four-prefix.

WidthSix supplies every required length. Seven helpers are exact8cea/94259 copies, with the new four-cell/fifth arithmetic kept explicit. This generic bound is intended for the C predecessor composition and does not by itself exclude an entire profile.
