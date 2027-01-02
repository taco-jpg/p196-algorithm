# Generalized derivative Q width edge and cyclotomic pal-mask rank exchange

Two exact safe-component relations, neither yet a closed recurrence. They generalize the literal derivative-source bridge and retain original true decimal reverse-add. Set x=10, U_l=(x^l-1)/9, M_l=x^l-1, Phi_c(C)=x^c-R_c(C-1) for c digits of C-1, with R_c padded reversal of the declared block.

## Generalized Q width+1 edge

Let a>=2, A=d U_a (1<=d<=9), C=M_a=x^a-1. Let S be a nonzero pal binary mask padded length M-1, outer zero run j>=a+2 and each 1-run and internal 0-gap length>=a+2. Define
~~~~
N=A M_M + 9 C S
H0=11x^(M+a-1)-11x^(M+a-1-j)
N2=H0+9(2x^a+9)S
N3=H0+99(2x^a-1)S-99.
~~~~
Then N2=f(N), N3=f(N2). Actual widths M+a,M+a+1,M+a+1. Now let M'=M+a-2 and choose C' via
~~~~
C'-1 = digits 1 (d0+2) W d0,
0<=d0<=7, W arbitrary palindrome of length a-2 (possibly zeros/empty).
Q=100 M_M' + 90 C' S.
~~~~
Then Q has true width M+a+1 (one wider than N), f(Q)=N3. This is an actual unequal-age width-increasing component edge, plus nominal factor rank M->M+a-2. N and Q themselves need not be divisible by their nominal factor because of the payload.

### Proof
Use the exact physical derivative reversal formula from pal-mask-derivative-width-edge (same signed block derivation, widths generalized):
~~~~
f(A x^M-B0+C(x-1)Z)
=(A+x^(a-b0)Phi_(b0)(B0))x^M+R_a(A)-B0
 -11x^(M+a-1-j_Z)
 +9[C Z+x^(a+1-c)Phi_c(C)R_(M-1)(Z)],
~~~~
where a=digits(A), b0=digits(B0-1), c=digits(C-1)=digits(C), C units nonzero, all payload runs/gaps >=c, and sufficient outer separation. The first negative pulse borrows once from low -B0; all later negative pulses separated, final positive pulse clears borrow before top cap A. For A repdigit, Phi_a(A)=11x^(a-1)-A, R_a(A)=A. For C=x^a-1, Phi(C)=x^a-R(x^a-2)=x^(a-1)+1, so C+x Phi(C)=2x^a+9. This yields N2 and its true wider width.

For N2, per 1-run h the inner product 9F U_h=F M_h with F=2x^a+9 (width a+1) reverses to Phi(F) M_h=(2x^a-2)M_h. Blocks remain disjoint. Relative full width M+a+1 vs mask padded M-1, the reversed inner terms shift exactly one position, so total reflected inner part is 9x(2x^a-2)S. Upper stock H0=11M_j x^(M+a-1-j) has own reflected part99 M_j. Its low digit9 overlaps inner high digit2 in exactly one column, giving digit1 and carry to next upper digit8 (becomes9), no further carry. Reverse correction -99 x^j, cancels the upper stock's +99x^j. Hence R(N2)=9x(2x^a-2)S-99, and N3 follows. True leading digits of N3 are 11 (highest two inner digits21 overlap high low digits89, carry propagates through its 9 stock to the next0), units 01, so safe.

For Q use derivative formula A=100,B0=100,a_source=3,b0=2,M'=M+a-2,Z=xS,j_Z=j+1,c'=a+1. Its true top100 fits (final positive pulse clears borrow), Phi_2(100)=1, R_3(100)=1. Reflection R_(M'-1)(Z)=x^(a-3)S (if a=2, S/x; exact because S trailing j). The body term is 9[10C'+Phi_(a+1)(C')]S. The digit grammar ensures
~~~~
R_(a+1)(C'-1)=10(C'-1)-12x^a+21,
10C'+Phi_(a+1)(C')=22x^a-11.
~~~~
Indeed v=C'-1 begins 1,d0+2, ends d0, and its middle word is palindrome. In 10v-12x^a+21 the leading term cancels against 12x^a, leaving top d0, tens d0+2 with no carry, units1, and unchanged reversed middle; valid also when d0=0 (padded reversal leading0). This gives precise f(Q)=N3.

N safe directly from first/last digits d,10-d if d!=5; if d=5, N2-2N=(11x^(a-1)-2A)x^M-11x^(M+a-1-j)+99S+2A<0 (first coefficient 0 for a2, negative for a>2; outer separation bounds S< x^(M-j-1)/9). N2 trails at least j zeros, Q at least two, both nonzero leading. N3 as above leads 11 and ends01. True source widths follow disjoint top block; Q rank M' with 3-digit top100. No padded full-width approximation.

## Cyclotomic pal payload exchange

Let u>=4, rho=x^(2u)-x^u+1=(x^(3u)+1)/(x^u+1). S nonzero pal binary padded M-1, outer zero runs j>=3u+1; each 1-run length is a multiple of 2u and >=4u; each internal zero gap >=3u. Then S' =rho S is a literal pal binary mask padded M+2u-1, outer zero runs same j, runs/gaps >=u. Indeed on each old run U_(2tu), divide by x^u+1 to leave even-indexed u-blocks; multiply by x^(3u)+1 to add odd-indexed u-blocks shifted by3. Disjoint parity blocks, all boundaries u-aligned; separated old runs maintain gap >=u after growth by2u. Polynomial reciprocity preserves the padded pal relation.

Let c=3u, and choose C-1 c-digit so mirrored digit differences are coefficients of
~~~~
Z=1-x^(3u-1)+x^(2u-1)+x^(2u)-x^(u-1)-x^u.
~~~~
This is exactly anti reciprocal degree3u-1, all coefficients in {-1,0,1}. One explicit choice starts all digits4, then for every lower index i and reflected upper k=c-1-i sets upper digit 4+Z_i, lower4. This has R_c(C-1)-(C-1)=Z and C units5. Thus
~~~~
C+Phi_c(C)=x^(3u)+1-Z=11x^(u-1)rho.
~~~~
Take A=d U_(3u-1), A'=d' U_(u-1) with d,d' in {1,2,3,4,6,7,8,9}, and C'=e U_u,e1..9 (repdigit). Actual sources
~~~~
N=A M_M+9C S,
N'=A' M_(M+2u)+9C' S'
~~~~
have shared first actual successor and true source width M+3u-1. In both derivative reversal formulas a+1=c, so payload coefficients9(C+Phi(C)) and9(C'+Phi(C')) are equal after S'=rho S, since repdigit C' has C'+Phi=11x^(u-1). Rank plus2u is offset by amplitude width minus2u; outer endpoint total M+a constant and j same, repdigit baseline constant R(A)-A=0, so literal outputs equal. The strengthened old run/gap/j guards permit all normalizations; new runs/gaps>=u meet c'=u. Both sources are nonpal (first digit d or d', last digit10-d or10-d', exclude5); common successor trails zeros and has nonzero leading digit. No width increase here, only exact exchange of coefficient width for nominal mask rank.

## Missing recurrence
Generalized Q produces actual source-width+1, arbitrary rank increment a-2; cyclotomic exchange transfers large coefficient width to larger mask rank with no width growth. A literal role combining them recursively is still absent. In particular, direct Q pulse factor C'=q rho with q>=2 having digits(q-1)=d<u fails: C'-1=q rho-1 normalizes to a leading q-1 cap, one complement block x^u-q, and low q-1. Reflection equals R(q-1)rho+x^(u+d)-x^d. Its Q coefficient equation R(C'-1)=10(C'-1)-12x^(2u+d-1)+21 compares high and middle block coefficients to force R(q-1)=10q-12x^(d-1) and R(q-1)=10q+x^d, contradiction. This only excludes that directly separated coefficient repick, not other joins.