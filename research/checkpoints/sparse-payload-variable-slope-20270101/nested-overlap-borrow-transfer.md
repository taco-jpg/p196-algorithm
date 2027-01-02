# Exact overlapping nested-factor transfer and alternating-borrow exit
2027-01-02. Paper derivation and executed integer checks; no kernel validation, no existence claim. Builds on post-contact-nested-positive-factor.md and the pinned cyclic-stride reconstruction.

## 1. Exact physical overlap, all d<=e
Let e>=2, 1<=h<e, Q=10^e, R=Q-1, P=10^(e+h)+1, 2<=K<=Q, A=K-1, d=digits(A), H=floor(A/10^h), L=A mod 10^h, B=A-H. Write rev_j for padded j-digit reversal. Set V=10^d-rev_d(A). The source is N=KPR, its true width w=2e+h+d. Let c_i be the ordinary outgoing subtraction borrow of A-H at position i (c_-1=c_(d-1)=0). Set C=sum_(i=0)^(d-2) c_i 10^(d-2-i), J=99 C.
Then the exact physical identities are
    reverse10(N)+Q J = P R V,
    step(N)+Q J = P R (K+V).
For d<=h this is the previous separated identity (H=J=0). For d>h, X=KR=A Q+(Q-1-A); with shift S=10^(e+h) the true decomposition is
    N=(X+H) S + L Q+(Q-1-A),
    X+H=A Q+(Q-1-B).
The upper block has genuine width e+d, since A is true d-digit and 0<=B<Q. The lower block is padded e+h digits. Reversing these exact blocks gives reverse10(N)=PR V+Q[rev_d(A)-rev_d(B)-rev_d(H)]. The latter difference is -99 C: subtracting H from A gives B+H=A, with the same carries as the borrows c_i. Reversing the digit identity a_i=b_i+h_i+c_(i-1)-10c_i proves the formula by telescoping. There is no additional top carry. Ordinary reversal drops zeros only from the reversed result, not the physical source width. The digit mass is exactly 18e-9 sum c_i, because ds(B)=ds(A)-ds(H)+9 sum c_i and ds(A)=ds(H)+ds(L).
 
## 2. Exact factor fate, including actual factor loss
0<=J<=11(10^(d-1)-1)<min(P,2R), gcd(Q,P)=gcd(Q,R)=1. Consequently P divides step(N) iff J=0. R divides step(N) iff J=0 or J=R. For d<e the latter cannot occur. For d=e, J=R requires e even (99 divides R) and C=R/99, whose ordinary digits are 101...01. Thus c_i=1 iff i even (i<e-1). This requires h=1: for h>=2 the position e-2 has H digit zero and incoming borrow zero, making its required outgoing borrow 1 impossible. Conversely this exact alternating borrow pattern gives J=R. In the exceptional case
    step(N)=R[P(K+V)-Q],
so the positive factor is lost but the rank survives in a genuinely different signed quotient. This is not an alias substitution.
For any K=2 mod9 in the domain the source is nonpalindromic: if N=reverse10(N), the balance implies P|QJ, hence J=0. Then K=V implies K=1 mod9, a contradiction. On every carry-free continuation K+V=2 mod9, so this proves safety throughout the enlarged scalar interval until factor loss (or K>Q). No fixed-offset assumptions.

## 3. Explicit parametric exceptional entrances and safe exit
For e=2r>=4 choose A with zero digits at even positions, peak 1 at every odd position except position 1 whose peak b in 1..9 satisfies b+r-1=1 mod9. K=A+1=2 mod9, h=1. Each even column of A-H borrows, each odd column clears; the top digit is 1. Thus J=R. Put U=A+1-rev_e(A); U>0 since A starts 1 and ends 0, and U is divisible by 10 since rev_e(A) ends 1. K+V=Q+U. The actual output is
    T=R[(10Q+1)(Q+U)-Q].
It ends in zero, hence is nonpalindromic. Its width is exactly 3e+2: U>=2 and the expression exceeds 10Q^3, while step(N)<2*10^(3e+1). N has width 3e+1, ends 9 and starts 1. The concrete e=4 example is 1090901808909 -> 10188982899810. This is an exact finite entrance/exit with factor loss, not a Lychrel witness.

## 4. Rank ceiling for ALL same-next aliases of this exceptional exit
Since T starts 1 and ends 0, a nongrowing width-(3e+2) preimage is impossible: its outside raw sum is either 0 (impossible true leading digit) or 10 (impossible final carry 0). Thus all preimages have width w=3e+1 and the same symmetric raw tape q by the pinned outer-to-center reconstruction. All have digit mass 9*(3e/2). For any candidate rank f, divisibility by 10^f-1 forces each cyclic rotated folded word to be a positive multiple of the modulus, giving positive cyclic carries whose sum is digit mass/9. Thus f<=3e/2. At equality all carries must be 1, giving each folded column t_j=9 and each folded raw column Q_j=18. But q_0=q_(w-1)=10 (outer source digits 1 and 9), and w-1=2f, so Q_0>=20. Contradiction. This excludes all aliases at or above 3e/2, even with factor loss.
For a retained-factor alias f>e, there are at most three digits per residue column. The pinned 99*cyclic-carry reversal identity forces carry period dividing gcd(f,2), hence f divides twice the carry mass, 3e. No integer quotient 3e/f lies strictly between 2 and 3. Together with the ceiling this excludes every f>e retained-factor alias. Medium-rank factor-losing candidates e<f<3e/2 remain governed by the exact stride-two carry reconstruction, not by substituting a numerical factorization for a physical return. No assertion that these entrances are reached from K=308.

## 5. Status
Executed Python regression: 84,090 general cases, 48,453 nonzero overlap corrections, 1,741 exceptional rank-retaining cases; 99 explicit exceptional family cases (e=4..200). All assertions passed. These corroborate the paper derivation; no all-time closure, no genuine finite Lychrel seed. Lean/lake absent locally, arithmetic and concrete original-step draft uncompiled. Serotine join AGENT_LIMIT; live root README remains unresolved. The new interface is the signed quotient P(K+V)-Q, with an actual safe trailing-zero exit and a strict alias rank ceiling, not a recursive return.
