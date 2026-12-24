# Nongrowing incoming edge for the exact paired word

This is the width12→12 case only. The complementary width11→12 growth case is separately owned.

Let p[i] be the predecessor's reflected digit sum, c[i] its actual carry, 和 y[i] its output digit. The ordinary equations are y[i]=p[i]+c[i]-10*c[i+1], with c[0]=c[12]=0 和 symmetric p. The fixed target requires y[i]+y[11-i]=[6,12,16,11,0,13,13,0,11,16,12,6][i].

A consistent explicit assignment is p=[3,6,8,5,10,6,6,10,5,8,6,3] 和 c=[0,0,0,0,0,1,0,0,1,0,0,0,0]. The resulting least-significant-first output is[3,6,8,5,0,7,6,0,6,8,6,3], representing368606705863.

The root-supplied positive predecessor234353352431 realizes this reflected row. Its reverse is134253353432. Its alternating digit sum is0; the finite check 和 Lean source will directly certify11-divisibility.

The produced target has ordinary successor737114312726. That is time1 of the already established original Clock0100111000Control. Every later state will be consumed from that theorem using LychrelCertificates.orbit_add. Only the two new initial rows/steps are checked here; no downstream trajectory or old word obstruction is reevaluated.

The intended endpoint includes positive canonical widths, the exact full target word, initial11-divisibility, the complete shifted clock00100111000, 和 first palindrome11. No actual196 membership is asserted. No solve, seed census or width sweep is used.
