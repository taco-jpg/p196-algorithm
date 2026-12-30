# High13 fifth12 transport

The public entry uses one capsB row sequence, a permitted base, the original phase11 prefix [1,7,5*k], and actual phase13 cut4 equal to one. Accepted e7f44 supplies phase13 [8,6,6,8,12] and cut5 one; accepted6c40 supplies width at least seven.

The new profile retains x,y as the actual phase13 sixth/seventh cells; a,b,c,d as actual phase13..16 cut6; e as phase13 cut7; and f as phase17 cut5. No two suffix bits are identified.

The actual recurrences supply (x+a)/10=1, (sixth15(x,a,b)+c)/10=1, and a=(y+e)/10. Four exact row steps produce phase14 [17,12,12,17,5,s], phase15 [8,11,6,11,13,t], phase16 [17,2,14,3,8,u], and phase17 [10,7,8,11,w]. Here w=u%10+8+(u+d)/10.

Consequently w is at least8, with no added width premise. The necessary x cover is {11,12,13,14,16,17,18}. If x=11, then y>=9; if x=14, then y<=9. If x=11 or x=16 with a=0, phase17 fifth is8 and its actual cut4 is0. If x=13 or17, phase17 fifth lies between11 and16 and its actual cut4 is1. Each late-cut result retains the distinct f bit.

PURE31a3 passed Root's sole first original in9.222729 seconds with12 clean audits. Actual2467 failed at two local x/y versus Fin-valued X/Y simp matches; all six dependent sorryAx prints were rejected and no object adopted. Successor216115 changes only those two proof sites, preserving16 types and15 other blocks. Its first Root invocation passed in6.570644 seconds with six clean audits. Runtime made no native or diagnostic call.
