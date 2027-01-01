# Literal rank p+1 migration and next samefolded rank recoding

Use canonical even-p two-cap N3 formula from 36a2584a28329fbda3db2c1e36c3f2270d52c6dd. Assume p≥4 even, Q=10^p, J=10Q, r=p+1 odd, u=r·a, w=r·b+1 with a,b positive odd (u≥3,w≥2). Then X=Q^u≡1, Y=Q^w≡Q modulo J−1.

N3=E0 X²Y+E1 XY+E2 X+E3, all caps p+1 digits padded. Exact identities E2=E0+11, E1=E3+11Q/10. Ordinary N3 F has true flat clock (head q0=9 with strict-low inward next q). New coefficients AA=E0+rev(E3), BB=E1+rev(E2), CC=E2+rev(E1), DD=E3+rev(E0), all reversals padded p+1. AA,CC width p+1, BB,DD width p+2; disjoint gaps remain large. N4=AA X²Y+BB XY+CC X+DD. Head raw cap of N3 has reflected pair sums18 except positions1,p−1 sum16, including p4. Thus S=E0+E3+rev(E0)+rev(E3)=2(J−1)−2(10+10^(p−1))=99Q/5−22. From cap identities and reversal of +11 / +11Q/10 (no internal carry) we get AA+BB=S+22Q/10=22(Q−1), CC+DD=S+22=99Q/5. Consequently N4≡Q(AA+BB)+(CC+DD)≡0 modulo J−1 because multiplying by10 gives22(J−1). Literal N4 factor at new rank r, not doubled rank2p. Its quotient H4=N4/(J−1)−1=QA A*S_{p(2a+b)}(J)+QB B*S_{p(a+b)}(J)+CC*S_{pa}(J)+(11Q/5−1), where QA A denotes Q·AA and QB B denotes Q·BB. Width L4=p(2u+w+1)+1≡−1 mod r.

Next original G occurs because N4 head raw q0=18, giving width L5=L4+1 divisible r. Rank J literal then lost: normalization of raw N3 head q and its reversal gives outgoing carry masks a_i,d_i (low-to-high), a0=d0=0, a_i+d_i=1 for i≥1 (strict complementary categories, center and final9 retain complementary bits). One normalizes to AA width p+1, other DD width p+2. Reversed carry masks therefore K_D+10K_A=(Q−1)/9, so rev(DD)+10rev(AA)=10S−99(Q−1)/9=187Q−209. Since CC=AA+22 (ends19→41) and BB=DD+22Q/10 (leading three digits increase second/third by2), rev(CC)−rev(AA)=−77Q/10, rev(BB)−rev(DD)=220. Actual R(N4) has high/middle-low exponents shifted −1 for DD,BB width p+2. Thus 100 R(N4)≡rev DD+10rev CC+10rev BB+100rev AA=198(J−1)+99 mod J−1, so N5≡99Q/10 ≠0 mod J−1.

## Exact width-aligned gauge on N5

Raw cap normalization from prior strings gives N4 head H4 length p+2; middle cap M4=reverse(H4) except local changes −6,+5 at positions1,2 from the outer end. Both caps flanked by zero except true head, which under G agrees with zero-flanked local pulse (q0=18, pending digit1 equals high digit produced by virtual outside raw0 with inward carry1). For p=2t+6,t≥1, H4=[18,11,9,10^(t−1),11,9,7,8^(t−1),9,2,9,1]; p6 H4=[18,11,10,9,8,2,9,1]; p4 H4=[18,13,9,0,9,1]. Ordinary local G with true carry gives H5:
 t≥2: [9,11,2,1,2^(t−2),3,1,17,15,16^(t−2),17,11,11,10,1]
 p8: [9,11,2,2,1,17,16,11,11,10,1]
 p6: [9,11,3,0,18,10,11,10,1]
 p4: [9,13,3,10,9,10,1].
M5=reverse(H5) with local changes −6,−1,+5 at indices1,2,3. This follows because all other low/high normalized digits for M4 match reflection of H4; at its first four cells changes in raw sums and carries produce output differences (0,−6,−1,5), while following strict raw cell resets both carries. Both windows length p+3=r+2, H5 starts folded index0, M5 starts folded index pu−1≡−1 mod r. All other raw sums zero; true even width center absent.

Aggregate raw sums by residue j modulo r, using the low-side folded indices. Reflection of actual digit positions at width multiple r maps j→p−j. Thus for nonfixed residue pair j,p−j, aggregate total T_j is sum of both residue classes of raw folded q; fixed center residue p/2 directly gets sum of its raw folded class. By the explicit H5/M5:
 head indices0,r give H0=9,H_r=10; combined U0=2(9+10)−6=32.
 U1=H1+H_p=22, U_p=H1+H_p+1=23.
 U2=H2+H_(p−1)+5=18, U_(p−1)=13.
 U_(p−2)=18 (p4 fixed j2).
 Other reflected pair totals are H_j+H_(j+1)+H_(p−j)+H_(p+1−j)=36, by the repeated2/16 runs and boundary values 1,2,3 vs 15,16,17; fixed residue U=18. Hence T_0=55,T_1=35, other nonfixed pairs36, fixed18.

Select aggregate actual digit sums by residue V=[27,17,18^(p−2),28]. For each physical folded pair raw sum q_i, allowed low digit interval [max(0,q_i−9),min(9,q_i)], high=q_i−low. Contribution to a chosen residue of a reflection pair has an integer interval centered at q_i/2. Aggregate interval is centered at T_j/2 and contains its floor/ceil. The leading-digit requirement reduces the upper bound for residue0 by at most1, and q0=9 gives slack9 before reduction. Thus V_j attainable independently for each pair, as floor/ceil of total. Fixed residue equals18 automatically. Explicit construction: assign minimum contributions to canonical lower residue of every pair; distribute required remaining units greedily among available interval capacities. This preserves every raw sum and true leading width. Result tildeN5 nonpal (q0=9 odd forces different exterior digits), same original next as N5, and divisible J−1: cyclic decimal carries c0=3,c1=3,c2=2,c3=…=c_(r−1)=2,c_r=3 give V_j+c_j=10 c_(j+1), all cyclic output digits zero modulo10^r−1.

This gives a literal rank increment p→p+1 on N4 and genuine same-next gauge representation of that rank on actual N5. It does not yet close a recursive source class or show all-time safety. The doubled rank2p was already lost; this is different rank migration. Original physical clocks N2,N3,N4,N5 safe: N2 prior proof, N3 raw caps explicit and actual distinct endpoints (even p sample leading5 units4 by E0/E3), N4 outer head q0=18 and its first/last9 (may agree but second raw pattern? literal An starts9, Dn units9; next digits6 vs5, p4 7 vs6), N5 q0 odd9. Checker uses 36 parameter choices p=4…20 even,a,b=1,3, exact original arithmetic, literal factor/quotient, true widths, safe rows, raw caps, aggregate splits and same next. No Lean claim.

Replay: `node literal-rank-increment-and-gauge.js`.
