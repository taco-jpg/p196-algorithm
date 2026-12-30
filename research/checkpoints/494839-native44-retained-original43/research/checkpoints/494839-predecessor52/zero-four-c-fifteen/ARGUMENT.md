# Zero-four C/fifteen obstruction

Status: independent source review PASS; native compilation, canonical replay 和 endpoint audit pending. P196 unresolved.

Endpoint: W20ScalarT240.Terminal39ZeroFourCFifteenCut.caps_phase39_nine_eight_ne_source38_fifteen.

Assume original capsB, independent b0/80/160, actual39.take6=[10,9,11,11,9,8], actual38.take5=[6,12,8,12,15]. Width-six 和 scalar-tail give width>=7: sixth39=8 differs from scalar39=10/4/16.

Reuse Terminal39ZeroFourEarlier.caps_phase39_eleven_eleven_earlier (d054, source-reviewed/canonical-pending). Its three paired38/37 histories reduce to actual37.take4=[12,15,13,15] by the supplied actual38 prefix.

Let y=actual37 fifth,u=actual38 sixth,z=actual37 sixth. Same37 depth5 gives
6+(15+(y+c)/10)%10=12;
(y+1)%10+(y+c)%10=15.
These force y17 和 actualH37(5)=0.

Same38 depth6 gives
(u+1)%10+(15+(u+c38)/10)%10=8,
hence u2/11. Same37 depth6 gives
8+(17+(z+c37)/10)%10=15;
(z+1)%10+(z+c37)%10=u.
Thus (z+c37)/10=0. The wrap z9 gives u9, excluded; other cases give z<=5.

For actual moving36 at depth7, source[13,a,b,d,e,f,g] has target[12,15,13,15,17,z]. Write j=(g+c36)/10,k=(f+j)/10,m=(e+k)/10,n=(d+m)/10,p=(b+n)/10,q=(a+p)/10. Successive coordinates give a8/17,b7/16,d6/15; then either e9,d6,k0 or e18. Target fifth17 forces f8/17. Its high digit(f+j)%10>=7 forces target z>=7, contradiction.

Every edge comes from the same original rows. Original240 rows/closing edge 和 independent laps remain unchanged. No free carry, extra width, D-family or finite-search premise.

Only the C-profile fifth38=15 subcase of actual39[10,9,11,11,9,8] is removed. Other zero-four profiles 和 C-profile fifth38=6 remain. No whole-D14 exclusion, Construction witness or P196 decision.

Nine structural helpers are exact credited copies from8cea, also used by d054/56be. New moving-coordinate bound adapts56be notation but proves a different target inequality. Private partiala882 is preserved. Frozen31 和 frozen43 source selections remain unchanged.
