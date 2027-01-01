# Alternating odd-cyclotomic literal blocks: forced normalization

Let p≥1, Q=10^p, j≥3 odd, U,W∈[0,Q), and H have p+h true digits, h≥0. Write T=10^h, and R_d for padded d-digit reversal. Define N=H | comp_p(U) | U | ... | comp_p(U) | W, with j blocks total, and ψ=(Q^j+1)/(Q+1). Direct expansion gives
N=(U+1)ψ+(H−U)Q^(j−1)+W−U−1,
rev(N)=T[(R_pU+1)(ψ−1)+(R_pW−R_pU)Q^(j−1)]+R_(p+h)H.
Let k=floor((U+T(R_pU+1))/(Q+1)).
Then exact normalization of alternating coefficients gives
U′=U+T(R_pU+1)−(Q+1)k,
H′=H+T(R_pW+1)−k,
W′=W+R_(p+h)H−Qk.
If U′,W′∈[0,Q), H′>0, the actual N+revN equals the same literal encoding with H′,U′,W′, and true h′−h∈{0,1}. This is the *map-valid* branch only. Degenerate U′=Q, invalid W′, or reclassification through other carry patterns are not excluded.

Exact two-block absorption: S(U)=(Q−1−U)Q+U. If H mod Q²=S(U) and h≥2p, represent the same N with Hnew=floor(H/Q²), jnew=j+2, hnew=h−2p. This is literal equality, not merely same-folded equality. Replacing h by h−2p leaves the U′ remainder unchanged modulo Q+1.

Forced alignment for ANY infinite map-valid fixed-j orbit: since actual positive N strictly grows at every clock, h is unbounded and nondecreasing. For h≥3p+1, validity of W′ yields
|R_(p+h)H − TQ(R_pU+1)/(Q+1)| < 2Q.
Divide by T/Q. The rational target Q²(R_pU+1)/(Q+1) has distance ≥1/(Q+1) from either adjacent integer (since 1≤R_pU+1≤Q and gcd(Q,Q+1)=1), while the error <2Q²/T≤1/(5Q)<1/(Q+1).
Hence the highest 2p reversed digits (padded) equal floor(Q²(R_pU+1)/(Q+1))=(R_pU+1)(Q−1), whose two Q-blocks are R_pU and Q−1−R_pU. Thus H mod Q²=S(U).

Defect identity holds exactly:
H′−S(U′)=H−S(U)+T[(R_pW+1)+(Q−1)(R_pU+1)]−Q² k.
For h≥2p the defect is invariant mod Q²; therefore the forced alignment already holds upon first reaching h=2p. For any earlier h≤2p, the future increment terms are multiples of 10^h (h nondecreasing), forcing H≡S(U) mod 10^h. Upon reaching 2p one may absorb the two blocks, reducing h to 0; the remaining future still has the valid literal map because all subsequent old H have matching two-block suffix, with identical U′ remainder, W and actual numeral. Repeat. Thus every infinite map-valid fixed-j orbit normalizes into h∈{0,...,2p−1}, H=A10^h+S(U) mod 10^h, A true p-digit, j growing by 2 per 2p growth clocks. This yields a finite deterministic graph for fixed p, independent j. It does not cover arbitrary nonliteral aliases or nonperiodic block grammars.

An exact smaller cap formula: for x=S(U) mod T, R_h(x)=floor(T(R_pU+1)/(Q+1)), interpreted 0 when h=0; e=k−R_h(x)∈{0,1}. Then W′=W+R_pA−Qe; floor(H′/T)=A+R_pW+1−b with b=[x<k]. Actual new h′ determines whether the latter is retained or divided by10, and the full alignment residue is checked. This replaces the variable-length head by a fixed p-digit cap without approximate carry assumptions.

p=1 analytic exclusion: an infinite fixed-j valid orbit reaches odd h, where T≡−1 mod11 and R_1U=U. Thus U′≡−1 mod11, i.e. U′=10, contradiction. 

p=2 exact complete finite graph: states (h,A,U,W), h=0..3, A=10..99, U,W=0..99, 3,600,000. Direct literal-normalization formula followed by forced alignment and absorption yields 873,180 edges: 765,000 flat,108,180 growth (27,000 absorbed). Invalid states split into 180,000 U′=Q,1,710,000 W′ outside range,836,820 alignment mismatch. Deterministic DFS finds zero cycles, even without filtering palindrome hits. Therefore no infinite fixed-j map-valid branch for p=2. Scope excludes degeneration, rank-changing reembedding, and other carry branches; not an exclusion of larger p or of decimal Lychrel seeds. A finite map-valid cycle with absorptions would need separate full nonpal proof for all pumped j; no such cycle here.

The included verify.mjs code is exact independent BigInt reversal checks and forced-alignment constructions; p2.mjs uses exact integer arithmetic (all states <4,000,000; H<100,000 and all intermediate numbers <2^53), exhausts every normalized state and all deterministic edges. No p3+ graph scan.

Independent root replay of exact packet c71632335f4943a4f708ddbfdf1121506f79648d matched both receipts. Scope map-valid literal recurrence only, no existence result.