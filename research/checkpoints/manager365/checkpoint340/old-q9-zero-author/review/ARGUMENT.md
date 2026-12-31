# Conditional old-Q9 zero-profile refinement

Status: SOURCE_ONLY_UNCOMPILED. The complete coupled parent and every R/A alternative stay first.

## Actual profile trigger

Within the existing R_s=1,R_(s+1)=0 arm, A_s=0 selects the first OneZeroAProfile alternative, so A_(s+1)=0. The A9/A10 alternatives contradict this conditional A_s=0; the other two R profiles remain outside the implication and are retained unchanged.

## Adjacent zero outputs synchronize all six cuts

For the actual nongrowing B cells, write their consecutive cuts as a,b,c,d,e,f and coefficients x,y. The zero-output quotient identities give
x+a=10c, x+d=10b, y+c=10e, y+f=10d.
All cuts are actual bits. The first pair gives a=d,c=b; the second gives c=f,e=d. Nonnegativity of x andy then forces a=b: ifa=0,b=1, the equationy+b=10a fails; ifa=1,b=0, x+a=10b fails. This is a symbolic inequality argument, not a port sweep.

Thus all six cuts equal the original a=carry B s andx=y=9a. No new bit is selected. The same physical lemma applies conditionally to the retained C→B andE→C maps only after their actual target pair has been proved zero.

## New specialization of the full F→A balance

Let κ=carry B s. The B tile makes every ordinary/reflected B endpoint andinner cut equalκ. In the retained full balance, the B contribution is
100κ+10κ+99κ onthe left andκ+10κ onthe right.
Removing it leaves198κ; every other coefficient is even. Dividing the equality by2 gives the public ZeroProfileCefBalance with term99κ.

For A_t=carry C t+2carry E t andB_t=carry C(L−t)+2carry E(L−t), the exact equality is

99κ+100A_(s+2)+10B_s+99B_(s+1)
+400αF_(s+2)+40βF_(s−1)+396βF_s
=4F_(s−1)+44F_s+40F_(s+1)+4αF_s+40βF_(s+1)+A_s+10B_(s+2).

The names A_t/B_t in this display are weighted carry expressions only, not new rows. All B boundary variables have disappeared except the single actualκ. The shifted F outer cut remains J−(s−1).

## Conditional SAME-row zero continuation

Ifκ=0, the B coefficient pair is0,0, so the existing C map forces its own ZeroPairTile. Ifits actual ordinary carry at s is0, C_s=C_(s+1)=0, andthe same argument forces the E tile. IfE's actual carry is also0, its output pair is0,0.

The original room s+1<J is already retained before invoking the literal actual_a_window supplier at widths J,L on the SAME F andE. It returns the complete growing window, including previous/current/following coefficients, all true cuts, admissibility, terminalcarry1 andthe full map.

For that growing zero pair, the exact remainder equations are
y+l=10out, x+back=10outer, z+out=10nextOut, y+inner=10back.
Hence l=inner andout=back. Ifout=0, the true previous/following quotient recurrences force x=y=z=0 andall six internal cuts0. The extreme previous ordinary cut d andfollowing reflected cut nextInner remain bounded bythe retained window, without fixed values.

Ifout=1, nonnegativity forces x=z=9,outer=nextOut=1,y+l=10. The actual quotient recurrences atthose9coefficients give d=l,nextInner=l; back=1 andinner=l. Thus the second family is9,(10−carry F s),9 with exactly the stated correlated cuts.

## Precise remaining condition

The result does not forceκ=0, nor the conditional C/E carries to0. Ifany ofthose actual carries is1, its9,9 tile remains andthe complete prior coupled balance still applies. Even along the all-zero continuation, both F families remain; the zero family does not determine its two extreme cuts from the local cells. No profile occurrence, complete-word compatibility, actual196 membership, new caller premise or global exclusion is asserted.
