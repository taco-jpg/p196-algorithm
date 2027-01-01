# Multi-species quotient11 edge transfer across true extra-width growth

**Scope:** Exact symbolic finite transfer, not a closed recurrence or Lychrel existence proof, and not compiled Lean. Distinct from 343e3f22891248584fbfa9e39ef6efbfbdcaa612 (homogeneous 2/6 stocks). All digit words here are low-to-high. G/F refer to the actual length of n=11K, not the quotient.

## Faithful signed quotient for BOTH actual widths

Let K have L digits d_i, extended by zeros, and let e_i be the carry OUT of column i in 11K:
```
e_-1=0; e_i=floor((d_i+d_(i-1)+e_(i-1))/10), 0<=i<=L.
delta=e_L in {0,1}.
```
The actual length of n=11K is L+1+delta. The product digit polynomial is (1+z)D(z)+(z-10)E(z), with E=sum e_i z^i. Reflect at its actual axis L+delta and evaluate at z=10:
```
R(11K)=11*10^delta R_L(K)-99 C,
C=sum_(i=0)^(L+delta-1) e_i 10^(L+delta-1-i),
K^+=K+10^delta R_L(K)-9 C.
```
R_L(K) has the same integer value as the ordinary reversal. This is original reversal, including a trailing zero. For delta=0, a palindromic K with any nonzero e is nonpalindromic as n=11K. Do not apply this implication without checking delta.

## Arbitrary ternary high-odd tape, exact GF with quotient width +2

Take ANY palindromic d over {5,7,9}, beginning [9,7,9]. All internal adjacent sums are >=10. Thus e_0=0 and e_i=1 for 1<=i<=L, including e_L. Exact first quotient q has length L+1:
```
q_0=0; q_i=d_(i-1)+d_i-9 (1<=i<=L-1); q_L=9.
```
Indeed the raw signed coefficient of K+10K-9C is d_i+d_(i-1)+e_(L-i)-e_(L+1-i). At i=0 it is 10, digit 0 and carry 1. At interior i the coefficient is d_i+d_(i-1), so incoming 1 emits d_i+d_(i-1)-9 and carry 1. At i=L the coefficient is 8, so incoming 1 emits 9 and stops.

The inner q_i are odd and symmetric about L/2. New multiplier carries w_0=w_1=0, w_L=w_(L+1)=1, and w_i=[q_(i-1)+q_i>=10] for 2<=i<=L-1, hence w_i=w_(L+1-i) there (odd+odd cannot be 9). Actual intermediate width L+3.

The exact second quotient a (length L+2) is
```
a_0=a_(L+1)=1, a_1=a_L=q_1-1=6,
a_i=q_(i-1)+q_i-9w_i (2<=i<=L-1).
```
Proof: raw signed digit for Q+10 R_(L+1)(Q)-9 C' is q_i+q_(L+1-i)+w_(L+1-i)-w_(L+2-i). At i=0 it is 1. At i=1 it is q_1+9, emitting q_1-1 and carry 1. At i=2 use w_L=1 to cancel incoming 1; thereafter interior symmetry gives raw T_i+w_i-w_(i-1), T_i=q_i+q_(i-1), with incoming w_(i-1), digit T_i-9w_i and carry w_i. At i=L incoming w_(L-1)=w_2 cancels -w_2, giving 9+q_1, digit q_1-1 and carry 1. At i=L+1 emit 1. This handles the actual center at any parity.

a is palindromic, begins 165 (since d_1=7,d_2=9), and has a multiplication carry at 6+5, so 11a is nonpal under delta=0. The first two n have leading 1 and units 9 and 0. Actual widths L+2,L+3,L+3: GF, quotient gains TWO digits, no stock-length assumption.

## Ordinary-width palindrome map with real growth axis

Let d be palindromic, outer digit in 1..8, multiplier tape e_0,...,e_L symmetric about L/2. Let h_i=[d_i>=5], r_i=2d_i-10h_i; extend by zeros. The exact first quotient digits are
```
u_i=r_i+h_(i-1)+e_(i+1)-e_i, 0<=i<=L,
```
omitting final zero if h_(L-1)=0. The signed raw digit is 2d_i+e_(i+1)-e_i; normalization carry is h_i. Only d_i=4,5 can cross the threshold under correction. For 4 a crossing would require preceding 5, e_i=0,e_(i+1)=1; for 5 a crossing requires preceding 4, e_i=1,e_(i+1)=0. Both contradict symmetry at the tie (sum9 implies equal carry from either direction). At d=0 a negative raw digit after incoming carry is impossible since e_i=1 implies h_prev=1; at d=9 reaching >=20 requires h_prev=1 and e_i=0, impossible. All remaining cases follow from bounds.

For outer digit >=5, u has L+1 digits, leading 1, actual product width L+2. Let w_i be multiplier carries for u, w_0=w_(L+1)=0. If w_i=w_(L-i) for 0<=i<=L, second raw digit is u_i+u_(L-i)+w_i-w_(i-1). Thus when p_i=u_i+u_(L-i)-9w_i lies in 0..9, normalization exactly has carry w_i, incoming w_(i-1). If p_0 in 1..8, p is a palindromic quotient, actual calendar GF, axis shifted by one. This is a local adjacent-source-pair map, not fixed original axis.

## Three exact transitions on arbitrary alternating binary payloads

Let m>=4, y_0,...,y_m any palindromic binary word with y_0=y_1=y_(m-1)=y_m=1. Source d_(2j)=5+4y_j, d_(2j+1)=7; L=2m+1. First GF gives a of length M=L+2=2m+3:
```
a_0=a_(M-1)=1; a_1=a_(M-2)=6;
a_(2j)=A(y_(j-1),y_j) for 1<=j<=m,
A(0,0)=6, A(0,1)=A(1,0)=1, A(1,1)=5;
a_(2j+1)=5 if y_j=1 else 6 (1<=j<m).
```
Direct substitution in high-odd formulas. Only {1,5,6}, so all adjacent sums avoid 9 and e is symmetric. Apply ordinary first map: u digits <=4 (r=0 or2 and correction at most2), no multiplier carries. Leading/unit digits of u are 3/2. Thus b=u+R(u) has digitwise sums without carry, b_i=2r(a_i)+h_(i-1)+h_(i+1), since e differences cancel. Both actual clocks F, length M for quotients.
```
b_0=b_1=b_(M-2)=b_(M-1)=5;
b_(2j)=2 if y_(j-1)=y_j=1 else 6;
b_(2j+1)=(2 if y_j=1 else 6)-l_j-r_j,
l_j=[y_(j-1)!=y_j], r_j=[y_(j+1)!=y_j].
```
b is palindrome, multiplier carry at 5+5. u has no carries and is nonpal, so 11u is nonpal. Distinct edge species 2,6 and vertex species 0,1,2 (1-vertices), 4,5,6 (0-vertices).

### Next actual growth, isolated-defect carry species

b multiplier tape symmetric: between 2 edge and vertex sum <=7; between 6 edge and 1-vertex sum <=8; between 6 edge and 0-vertex sum >=10. Guard sums 10 and7. No ties.

Let v be ordinary first map on b, length M+1. Direct local evaluation:
* 1-vertex: v_(2j+1)=4-l_j-2r_j, in 1..4.
* 0-vertex: v_(2j+1)=9 if l_j=r_j=1, 1 if l_j+r_j=1, 3 if l_j=r_j=0.
* edge2: v=4 except first interior edge v=5.
* edge6: v=2+h_prev+e_next-e_prev in 1..3; before isolated 0 vertex v=3, after it v=1.
* low guard [v_0,v_1,v_2]=[1,0,5]; high guard [v_(M-3),v_(M-2),v_(M-1),v_M]=[4,1,0,1].

Therefore v's multiplier carries w_i=1 precisely if pair (i-1,i) contains a vertex of type 101 in y (middle 0). Such vertex gives 9 and neighbors 3,1; both adjacent sums >=10. All other adjacent sums <=8 except possibly v_2+v_3=9 whose incoming carry is 0 since v_1+v_2=5. No hidden ripple. Thus w_i=w_(M-i), w_0=w_(M+1)=0.

Use the growth map: c_i=v_i+v_(M-i)-9w_i. To verify valid digits, let s_i=v_i+v_(M-i)=r(b_i)+r(b_(i-1))+h_i+h_(i-1)+e_(i+1)+e_(i-1)-2e_i. Internal edge2/1-vertex gives s<=8. Edge6/1-vertex gives s<=6 (at least one change, r_vertex<=2). Edge6/nonisolated-0-vertex gives s<=6 (r_vertex<=2, h-sum2, e_i=1 and correction<=0). Isolated-0-vertex/edge6 gives r-sum10, h-sum1, correction -1, hence s=10 and c_i=1. All other pairs have w_i=0 and s>=0 since sum of actual digits. At guard c_0,c_1,c_2,c_3=2,0,6,6-or-8, and reflected. This exhausts pairs including true center. Thus c is exact palindrome and signed carry normalization is w_i. True GF: n_b length M+1, n_v and n_c M+2. Leading three digits of n_v are 111 and final three 511, by guard values, so not palindrome. c has carry from prefix2066 or2068 and ordinary width, so nonpal as n.

All seven original integer states are safe, with calendar GFFFGF, true width+2, quotient width+3. Payload may contain arbitrarily many interacting transitions. No homogeneous-run stock parameter decremented.

## Scope and next target

No closed family yet: c begins 206, not 979; sum9 ties in c may make multiplier tape asymmetric. Neither preceding map can be automatically iterated. Exact diagnostic examples y=110011 and y=1101011 have pal quotient returns at t8,t10 and only t10 respectively, both with FFGF after t6. Not a universal t10 proof or inductive renewal.

Next target: retain oriented signed sum9 tie discrepancies in c, rather than force symmetry, derive variable-delay edge/vertex transitions and a genuine cap reentry with nondecreasing payload. All claims above are symbolic arbitrary-length proofs. Companion literal checker (separate file) tested 864 alternating pal payloads and 1456 unrestricted ternary high-odd tapes. Finite checks are debugging only. No Lean compiler available, no Lean certification. No schedules changed.
