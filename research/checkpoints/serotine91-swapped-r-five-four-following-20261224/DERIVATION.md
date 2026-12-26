# Modified-U5 following Q2/Q4 branches

## Exact retained input and indices

Use the SAME admissible rows A,E,U,T,R,Q with A→E→U growing and U→T→R→Q nongrowing. Set j=i+2 and m=j+1. The unchanged FiveFollowingProfile gives A_j=14, E_j=4, U_j=10, A-low(j)=0, A-back(j)=1, A-low(m)=1, E-low(m)=0, E-back(j)=0, the complete ordinary Q ports/profile at j, and Q_j∈{2,4,9}. The previous selected-exit condition i+1<A/2 implies m<A and hence m<L=A+2. The Q_j=9 return is already a separate complete theorem and remains retained.

The Q2/Q4 arm gives U-back(m)=0, T_j=0, R-back(m)=0, R_j=1+T-back(m), Q_j=2+2*T-back(m), with next lows at m equal to (1,0,0). Thus Q_j=2 gives T-back(m)=0 and Q_j=4 gives T-back(m)=1.

## Q2 elimination using actual Q/S/Z cuts

Write S=next(Q), Z=next(S), W=next(Z), with widths L+1. At j the ordinary ports give Q-low(j)=1, Q-back(j)=0, S-low(j)=0, Z-low(j)=1. The accepted ordinary step profile at Q_j=2 gives S-back(m)=Z-back(m)=0. Actual growth/NG equations give S_j=12, Z_j=4, hence Q-low(m)=0, S-low(m)=1, Z-low(m)=0.

At the interior index m, Q_{m−1}=2 and Q-back(m−1)=0. Therefore S_m=Q_m%10+2+Q-back(m)≥2. The actual zero S-back(m) gives S_m≤9. If S_m≤8, Z_m=2*S_m+1+S-back(m+1)≥5. If S_m=9, S-back(m+1)=0 and Z_m=9. But Z-back(m)=0 and Z-low(m)=0 give W_m=2*Z_m+Z-back(m+1)≥10, contradicting the retained W-small premise. No inward carry is chosen freely.

## Q4 seven correlated following rows

For Q_j=4, the same inherited ordinary profile gives S-back(m)=1, Z-back(m)=0, S_j=14, Z_j=9, and next low cuts Q/S/Z=(0,1,1). The exact accepted FourTailStep at m therefore supplies its entire profile and Q_m∈{5,6,7,9,14,15,16}.

The incoming growth equations at m are

E_m=(A_m+1)%10+4+A-back(m),
U_m=E_m%10+4+E-back(m).

The actual U-back(m)=0 implies U_m≤9; the displayed growth equation gives U_m≥4. Let eta=U-back(m+1), theta=T-back(m+1), phi=R-back(m+1). All are the actual bounded carries. With entry low/back cuts (1,0),(0,1),(0,0):

T_m=(U_m+1)%10+(U_m+eta)%10,
R_m=T_m%10+(T_m+theta)%10,
Q_m=R_m%10+(R_m+phi)%10,
(U_m+eta)/10=0, (T_m+theta)/10=1, (R_m+phi)/10=0.

The Q cover leaves exactly the following seven correlated tuples. This is a symbolic interval split, with only these supplied rows substituted for the supplemental check; no assignment search is used.

| U_m | T_m | R_m | Q_m | eta | theta | phi |
| --- | --- | --- | --- | --- | --- | --- |
| 5 | 11 | 2 | 5 | 0 | 0 | 1 |
| 5 | 11 | 3 | 6 | 0 | 1 | 0 |
| 5 | 11 | 3 | 7 | 0 | 1 | 1 |
| 5 | 12 | 4 | 9 | 1 | 0 | 1 |
| 6 | 13 | 7 | 14 | 0 | 1 | 0 |
| 6 | 13 | 7 | 15 | 0 | 1 | 1 |
| 6 | 14 | 8 | 16 | 1 | 0 | 0 |

For completeness: U=4 gives either T=9,R=9,Q=18, or T=10,R≤1,Q≤3; U=7/8 violates R-back(m)=0; U=9 forces eta=0,T=9,theta=1,R=9,phi=0,Q=18. For U=5/6 the displayed four and three rows follow by the actual binary cuts. In every surviving row, next lows U/T/R are (0,1,0).

## Correlated SAME E/A profile

If U_m=5, the actual E growth/reflected equations force E_m=10 and E-back(m)=1; if U_m=6, they force E_m=11 and E-back(m)=1. In both cases E-low(m)=0 and E-low(m+1)=1. The A equations then give A_m=U_m+9*A-back(m), A-low(m)=1, and A-low(m+1)=A-back(m). Thus U=5 retains A∈{5,14}, and U=6 retains A∈{6,15}, with their actual low/back correlations. No predecessor-to-F assumption is introduced, and no global realization or blanket return claim is made.

