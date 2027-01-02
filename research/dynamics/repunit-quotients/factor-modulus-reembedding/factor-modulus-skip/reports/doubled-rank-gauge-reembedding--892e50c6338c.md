# Gauge-reembed the first lost doubled rank: all even p

This is an independent exact same-folded / same-next recoding of N3 from non-disjoint-stride-borrow-doubling.md. It does not show actual infinite recurrence or that N3 itself retains the factor.

Take p even≥4, Q=10^p, R=Q², u=2a+1≥3, w=2b≥2, X=Q^u,Y=Q^w, Δ canonical even, L=Δ, J=10Q, A=11(Δ−1), B=11(Q−Δ), C=11L. Exact N2=A X²Y+B XY+C X−C. All A,B,C have p+1 digits less than J; low subtraction gives N2 literal digits A | 0^(pu−p−1) | B | 0^(pw−p−1) | C−1 | 9^(pu−p−1) | J−C, with padded blocks p+1. Because J−C units2 nonzero, literal reversal has same width and equals rev(J−C)X²Y + (X²Y−JXY) + rev(C−1)XY + rev(B)X + rev(A), where rev is padded p+1-digit block reversal. Hence
 N3=E0 X²Y+E1 XY+E2 X+E3
 E0=A+rev(J−C)+1, E1=B+rev(C−1)−J, E2=C+rev(B), E3=rev(A)−C.
All E_i positive <J as explicit strings below; actual top E0 has p+1 digits, gaps positive for u,w.

For p=2h≥6, let t=h−3. Direct adjacent addition by11 gives C=26·8^t·90·1^(t+1)·38, A same ending27, B=83·1^t·09·8^(t+1)·62. Ordinary decimal addition/subtraction gives
 E0=53·7^(t+1)·91·2^t·65,
 E1=56·2^(t+1)·08·7^t·24,
 E2=53·7^(t+1)·91·2^t·76,
 E3=45·2^(t+1)·08·7^t·24.
Hence actual N3 ordinary folded raw head cap H=[9,5,14^t,15,9,3,4^t,11,9], then 0^(pw−1), then middle cap M=[11,13,4^t,3,9,15,14^t,5,9], followed by zeros to the true center (odd width, center digit0). Each cap has p+1 entries.

Choose actual digit split using four p+1-digit padded blocks:
 U=15·9^(t+2)·3·4^t·79,
 Z=04·0^(t+2)·6·5^t·08,
 V=99·4^t·3·9^(t+2)·56,
 W=30·5^t·6·0^(t+2)·42.
For p=4 use E0=53955,E1=56034,E2=53966,E3=45034 and U=16979,Z=03008,V=99966,W=30032.
Digitwise U + reverse(Z) gives exactly H, V + reverse(W) exactly M; no numeric carries in this statement, these are raw pair sums. Numeric sums U+Z=2Q−13 and V+W=13Q−2 via column equations. Define tildeN=U X²Y+V XY+W X+Z. Literal width equals N3, same gaps and center. Thus samefolded raw q/c holds and F(tildeN)=F(N3) exactly, since reverse-add uses only raw pair and center sums. tildeN nonpal (leading1, units8).

Modulo R−1, X≡Q (u odd), Y≡1 (w even), X²Y≡1. Consequently tildeN≡U+Z+Q(V+W)=13(R−1). Thus integral higher-rank quotient
 tildeH=tildeN/(R−1)−1=U S_(2a+b+1)(R)+VQ S_(a+b)(R)+WQ S_a(R)+12.
This restores the doubled-rank representation after the actual N3 rank-loss step by same-next gauge only. It does not yet yield a recursively renewed source class or a literal rank-retaining trajectory.

Companion replay uses original BigInt reversal, exact N3 polynomial, identical folded rows, true width, same next, divisibility and quotient formula for 99 cases p=4,6,…,24, u=3,5,9, w=2,4,8. No Lean proof claimed.

---

# Exact immediate loss of doubled modulus in both rank parities

Use non-disjoint-stride-borrow-doubling.md (main 6f790965aa9565dbdc5fa9bce24636b24b33c1fe) parameters p≥3, Q=10^p, R=Q², u=2a+1 (a≥1), w=2b (b≥1), Δ canonical, ε=p mod2. Put C=11Δ=cQ+e with 0<e<Q; c=3 if odd p, c=2 if even p. Define
A=C−11, γ=11+ε, β=10−c, D=A+εQ, E=(Q−e+c)Q+e−11.
All are legitimate block arithmetic. The raw low a coefficients of H2 are γR+D, plus γ−1 at the units block; middle b raw coefficients βR+E; high a+1 coefficients A. Normalization in base R therefore yields high-to-low blocks
  A^a | (A+β) | (E+β)^(b−1) | (E+γ) | (D+γ)^(a−1) | (D+γ−1).
Padding each to 2p digits gives true H2 width d=2p(2a+b)+p+1, since top A has p+1 digits.

Use exact stride-borrow formula at rank 2p from the preceding note. For N2=(R−1)(H2+1), decimal signed raw columns are h_(i−2p)−h_i+9[i<2p]. Borrow bits b_i start with b_0=0. Low initial block causes no borrow. At next block boundary i=2p, units increase1 from D+γ−1 to D+γ if a>1, or to E+γ if a=1. Their suffixes modQ are e+ε−1 versus e+ε, with no ripple. The negative unit starts borrow, and equal remaining digits in identical low blocks preserve it. In first middle E+γ, low p suffix is e+ε (same as D+γ); upper p block changes from c+ε to T=Q−e+c. Units of c+ε versus T are 4<7 for odd p (e ends6), or 2<4 for even p (e ends8). Remaining old high digits are all0, so borrow never clears. Thus exactly a whole blocks of borrow bits1 occur at indices 2p+1,…,2p(a+1).

At next middle E+β (if b>1), units decrease γ−β (5 odd or3 even), with no ripple, clearing the borrow. If b=1 the next block is A+β: its low p suffix is likewise e−11+β, so units decrease γ−β and clear; upper block changes from T to c and never starts a borrow since T units >c and its other digits >=0. With b>1, the later transition from E+β to A+β has equal low suffix and the same upper comparison, so no borrow. The only remaining nonzero borrow is at transition A+β→A (index i=2p(a+b+1)): A units5 odd or7 even, β7 or8, so adding β crossed a single decade; subtracting starts borrow at unit and clears at next digit, since A tens0 odd or2 even. All subsequent A blocks and high tail keep zero borrow. True product width is d+2p by highest nonzero digit and cleared high tail.

In reversed mask W=∑ b_i10^(d+2p−1−i), each full 2p borrow run contributes (R−1)/9 modulo R−1, while the singleton at index2p(a+b+1)+1 has exponent2pa+p−1. Therefore
  W ≡ a(R−1)/9 + 10^(p−1) mod(R−1).
Exact literal reversal identity yields
  N3=F(N2) ≡99W ≡99·10^(p−1) mod(R−1),
which is nonzero and <R−1 for every p>=3. Thus rank doubling is immediately lost at the next clock for every original parameter of the canonical family, regardless u,w. This is a rank-loss statement, not a claim of eventual doom or impossibility of later rank recovery.

Any literal reembedding into the same type of rank2p source requires true width divisible2p; current N2 width is p(2u+w+1)+1 ≡p+1 mod2p. Even same-next alias widths differ at most1, so requires at least p−2 further genuine growths. (At exact width equality at least p−1.) This width obstruction also holds for arbitrary payloads in the original source structure.

No Lean claim. Proof uses exact integer base-R normalization and original decimal stride-borrow identity.

---

# N4 cannot be gauge-reembedded at doubled rank (all even p, canonical source)

Use gauge proof36a2584a28329fbda3db2c1e36c3f2270d52c6dd. N3 four caps E0,E1,E2,E3 with common width l=p+1, exponent gaps pu,pw,pu. For even p N3 actual head q0=9 and q1=5/6 low, so next actual step is flat. Normalize reverse of each opposing cap sum: head high An=E0+rev_l(E3) has l digits; low Dn=E3+rev_l(E0) has l+1; middle high Bn=E1+rev_l(E2) has l+1; low Cn=E2+rev_l(E1) has l digits. These follow from cap raw endpoints and carry below them (H cap start9, second≤6; end9, penult≥10; M cap start11, second≥12; end9, penult≤6).

Thus actual N4 has expanded head and middle folded windows length n=p+2 (padded head high 10An, middle low 10Cn), with all rest zero. Any samefolded representative can choose its four padded window cap integers A,D,B,C (<10^n), actual high digit leading nonzero, with fixed raw pair sum windows H and M. Exponents give 10*Ntilde ≡ A+10D+Q(10B+C) modR−1. Put P=A+10D, S=10B+C. Each <11*10^n, positive. To be divisible R−1 there must be positive integers h,k<Q (Q≥10000, h,k≤1101 suffice) with P=hQ−k, S=kQ−h.

Represent weighted sum A+10D for a folded cap q of length n: choose low digits x_i and high y_i=q_i−x_i. Raw sum at decimal position j is x_(j−1)+y_(n−1−j), out-of-range0. Thus raw pair sums at positions j,n−j are q_(j−1)+q_(n−1−j) for 1≤j<n, and q_(n−1) for outer j=0,n. For 10B+C use reversed raw cap M^rev and same rule.

Direct boundary digits of original N3 caps H0,M0 give new H and M^rev: both weighted outer pair sums1; next weighted pair sums27 (H) and21 (M^rev); third weighted pair sums13 (H) and18 (M^rev). Explicit: H[0]=18,H[n−1]=1,H[n−2]=9,H[1]+H[n−3]=13. M[0]=1,M[n−1]=18,M[1]=3,M[2]+M[n−2]=18. For p≥6 H[1]=11,H[n−3]=2,M[2]=7,M[n−2]=11; p4 values13,0,5,13. These follow by ordinary addition of the prior cap raw profile from both ends; position at outer endpoint of the longer window is zero from the newly padded cap.

Use carry c for P, c' for S. Outer raw sum1, incoming units0 implies c1=c'1=0, no final overflow, and each unit output in{0,1}; hence h,k end0 or9. At top position n, digit m_h=floor((h−1)/100)≤2 and m_k=floor((k−1)/100)≤2. Let t_h=floor((h−1)/10) mod10 and t_k analog. Next raw pair equations have normalized digit sums 9+t_h−t_k and 9+t_k−t_h. Adding equations:
  27+21=18+10(c2+c_n+c'2+c'_n)−(c_(n−1)+c'_(n−1)).
Thus total high carry sum3 and c_(n−1)=c'_(n−1)=0.

Third head pair equation uses digit sum 9+((h−1) mod10)−m_k:
  4−((h−1) mod10)+m_k = 10 c3 − c2 − c_(n−2).
Left is between −5 and −2, right in {−2,−1,0,8,9,10}. Only equality −2; requires h ends9, m_k=2, c3=0,c2=c_(n−2)=1. But outer pair of S now has unit digit1 (since h ends9), top raw coefficient0 (outer raw sum1), and top digit m_k=2 would need incoming carry2, impossible.

Therefore N4 has NO samefolded representative divisible R−1 for any canonical even p≥4,u,w. This is a local immediate-rank persistence obstruction; N3's exact one-step rank recoding remains valid and later return is not excluded. No Lean claim.

Replay positive alias: `node doubled-rank-gauge-reembedding.js`.
