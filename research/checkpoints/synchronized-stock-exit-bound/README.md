# Synchronized-stock exit bounds under the original decimal dynamics

2026-12-31 Pacific. PAPER PROOF for the analytic pumping and exit bound below; exact finite arithmetic replay with full physical loop checks for the P53 example. **Not a Lean-checked theorem or an existence proof.** No original definitions changed.

Sources: WideMaskClosure at 00c5f93a03050a523e7e0b882756daef24fb9cb8; original lean/P196/FoldedCarryTransducer/Definitions.lean blob 7742b0b922e0e2de96fa9fba46253f11d211bac2; original LychrelDigitSums.lean blob b0-compatible source fetched at f77b8aa9d13251007d424a9eace94f5354149ab7; P53NeutralSplitRelay blob 8dcf9fb5be2cb8424b939463e9b9b7a8af4762d5; p53-neutral-split-extreme-front-balance.md at f77b8aa9d13251007d424a9eace94f5354149ab7. The original definitions are reverse10 n = reverseFuel n n 0, step n = n + reverse10 n, orbit n 0 = n, orbit n (k+1) = step (orbit n k), IsLychrel n = forall k, not Palindrome (orbit n k), and DecimalLychrelExistence = exists n, IsLychrel n.

## 1. Exact synchronized stock ray theorem

Let the folded word of a positive input have fixed true center c (none for even width; some 2z for odd) and ordered expression

    W(n) = U_0 V_1^(a_1*n+b_1) U_1 ... V_s^(a_s*n+b_s) U_s

with fixed words U_i,V_i over 0..18, nonempty V_i, integer a_i>0, integer b_i, and positive outer coefficient on the domain. Constant stocks belong in U_i. All exponents refer to the same parameter, not independent regular relaxations. Fix a horizon t and restrict to all exponents >=2t+1.

Then for each 0<=j<=t the actual folded row is

    W_j(n) = U_{0,j} V_{1,j}^(a_1*n+b_1-2j) U_{1,j} ... V_{s,j}^(a_s*n+b_s-2j) U_{s,j},

where all words are independent of n, |V_{i,j}|=|V_i|, and the true center and every actual overflow clock through j are independent of n. The palindrome status of the actual integer at every 1<=j<=t is independent of n. For j=0 one may use the canonical realization high_i=min(q_i,9), low_i=max(q_i-9,0) with the specified center. Its positivity and nonpalindrome condition are determined by q_0>0 and the presence of a q_i in 1..17, respectively, and are independent of n on the same domain.

Proof: Write L=2m+epsilon and the full symmetric raw coefficient vector as q_0,...,q_{m-1},[c],q_{m-1},...,q_0. Every physical carry c_i is in {0,1}, c_0=0, and c_(i+1)=floor((q_i+c_i)/10); output digit d_i=(q_i+c_i)%10. At one raw column, the carry function on {0,1} is constant zero for q<9, identity for q=9, and constant one for q>9. A composition of such functions is again identity or constant, hence idempotent. Consequently the carry transfer of V^r, and of its reversed copy, is independent of r>=1. All boundary carries between fixed factors, including actual outer overflow and center carries, are therefore independent of n. No high carry can be chosen independently of the actual terminal.

For paired index i, let A_i=(q_i+c_i)%10 and B_i=(q_i+c_(L-1-i))%10, where q_i is the outer-to-inner folded coefficient. In F the emitted pair sum is A_i+B_i; in G it is A_i+B_(i-1) with B_(-1)=1. Inside a repeated V^r, the first copy may use a transient low carry or the previous factor's high digit; the last copy may use a transient high carry. Each of the r-2 middle copies sees identical stabilized low/high carries at the corresponding positions, and identical previous high digit including its first position, so each emits one and the same |V|-column word V'. The first and last copies also have outputs independent of r>=3. Move their outputs to the adjacent U' factors. The actual G terminal extra pair and the actual F/G center depend only on the true center and boundary carries/delay, already fixed. Specifically for even G the new raw center is 2B_(m-1); for odd G the new last pair is (c+c_m)%10+B_(m-1); for odd F the new raw center is 2*((c+c_m)%10). Even F retains no center. This is precisely the original physical terminal rather than an arbitrary end cut.

At every emitted pair, the two output digits themselves (not merely their sum) have the same fixed-factor/repeated-middle-copy form. Thus existence of a mismatched reflected digit is invariant when the positive repetition counts vary. This proves palindrome independence for each actual output. Induct on j: before the next clock each exponent is >=3 and after it >=1. Each inserted copy yields exactly |V| emitted paired columns, so order is synchronized across all factors, and true width is L(n)+sum of actual growth bits. QED.

## 2. Explicit finite-exit bound, including arithmetic charge

Suppose the finite key classes and admissible mask tests on these rows are regular, with each given by a DFA of at most D>=1 states on the folded coefficients and a separate true-center symbol. They may additionally test finitely many congruences modulo divisors of M (e.g. M=9 for arithmetic charge, including fixed-factor and stock charges). On a ray the initial full digit sum is affine; each repeated block contributes its fixed digit mass times its repetition count. Original step doubles global charge mod9, and the factorized output also gives each marked stock's charge directly. To use mod9 take M divisible by 9. For arbitrary additional affine congruence tests, take M a multiple of their moduli.

Define

    N = max(0, max_i ceil((2t+max(1,D-1)-b_i)/a_i))
    P = lcm(1,2,...,D) * M.

For any regular test, a fixed word defines a function on DFA states. Its powers f^r satisfy f^(r+P)=f^r for r>=D-1: each point reaches a cycle in at most D-1 steps, and each cycle has length <=D. At n>=N the exponent of each block at every intermediate j is >=D-1 and >=1. Increasing n by P increases each such exponent by a_i*P, so every complete DFA word test is invariant, in stock order. All centers, clocks, actual palindrome tests, and stated congruences are invariant as well. Therefore any Boolean combination of these tests, including a Bad or missing-mask event at a specified intermediate clock or a prescribed sequence of finite keys and an exit by t, is periodic for n>=N with period P.

This implies a sharp usable form of the bound: if the exception set on the ray is bounded, then every exception has n<N. For a nonempty exception set its maximum input width is at most

    2*(sum |U_i| + sum |V_i|*(a_i*(N-1)+b_i)) + epsilon.

For an exception tested at row j the width bound is this plus j. If N=0 there are no finite exceptions. Conversely any exception at n>=N is pumpable to arbitrarily large *physical* widths by n+kP, without altering the synchronized order, true centers, or prescribed clock itinerary. It suffices to evaluate a single period [N,N+P-1] to distinguish bounded vs unbounded exits on this ray. This linear preperiod (in t and D, after accounting for slopes) uses physical binary carries directly instead of the general Boolean-relation semigroup preperiod. Multiple DFAs need not be determinized into their product for this bound, since each is separately invariant. A finite union of such affine rays takes the maximum of the corresponding finite bounds.

This is a fixed-horizon, marked affine-ray theorem, not an all-width classification of arbitrary regular languages, nor an all-time argument: the lower bound on the initial exponents grows with t. Nonregular key predicates other than the explicit congruence tests require separate analysis. In particular the theorem cannot turn a finite timer into a safe SCC.

## 3. Concrete exact P53 diagonal unbounded exit

Use exact A=A3, B=B3=reverse(complement(A)), C=C3 from P53NeutralSplitRelay, with lengths 52,52,53, sum C=459. Set all five independent split parameters equal to n. This is the actual word

    A 9^(n+8) B 18^(n+4) C 0^(n+5) A 9^(n+5) B 18^(n+7); c=18.

Its width is 581+10n and charge is zero mod9. The canonical positive realization is not a palindrome (outer q=1). The first 24 actual clocks, for every n>=58, are (FFFG)^6; all 24 original integer outputs are nonpalindromic, with true center 18 at the return phase. The exact output is

    A 9^(n+14) B 18^(n-2) C24 0^(n-4) A 9^(n+11) B 18^(n+4); c=18

where C24 has length 62, sum 522, and literal coefficients

    17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,10,6,18,17,16,9,4,4,3,1,0,0,8,7,13,11,9,1.

All five stock loops are checked at a common set of fixed base indices at every clock for n=58, with exactly equal original low carry, high carry, and G pending digit across the column, and both input and output coefficient equal to the stock symbol. Since each such physical self-loop can be copied d times without changing either boundary state or the terminal, the same check certifies the exact displayed edge for every n=58+d, not just sampled widths. The actual emitted digit-pair mismatch survives loop insertion. The replay compares each original step n+reverse(n) with the folded calculation. There are 6 actual growths; output width 587+10n. The C24 stock is still neutral, and the two exterior nine stocks have gained six columns each, but both intervening extreme stocks shrank. Thus any marked class containing this entire input ray and demanding a middle wall width <=61 at the return phase has an intrinsically unbounded genuine exit, not a finite exception removable by a width threshold. Including C24 is necessary for that key but not sufficient for closure.

For any finite cap B_max>=53 on this distinguished middle wall, the published exact separated front balance gives, after k complete 24-clock laps,

    N_k=n+8+6k, M_k=n+5+6k,
    H_k=n+4-6k-L_k, Z_k=n+5-6k-R_k, K_k=n+7-3k,
    |C_k|=53+6k+L_k+R_k,   0<=L_k,R_k<=18k.

Choose k=floor((B_max-53)/6)+1 and n>=48k+10. At each of the 24k intermediate clocks the five separated homogeneous shields retain an interior: each extreme stock loses at most one cell at each edge per clock; each opposed-nine stock has the exact original 24-phase port profile while shielded, with the stable middle surviving by the same one-cell edge estimate. The standalone outer and embedded inner exteriors follow their exact matching FFFG profile by the earlier zero-gap embedding and stock-loop argument. Thus the front identities apply for all k laps; no contact has occurred. At the final phase |C_k|>B_max. Since n can be arbitrarily large this is an unbounded exit from any finite collection of marked separated phase templates with that distinguished middle-wall width bound, even if their stock lengths have synchronized linear or charge correlations. This excludes the class architecture, not a reparsing that allows additional walls inside C, an unbounded C language, true contacts, or arbitrary Lychrel seeds. There is no claim that the intermediate or final state is Bad in the palindrome sense.

Independent arithmetic checks (n and n+9 in each line, every true clock, all five exact stock loop states):

    k=1 n=58  H=56  Z=54  Cwidth=62  L=0 R=3  decimal_width=1167
    k=2 n=106 H=98  Z=93  Cwidth=71  L=0 R=6  decimal_width=1653
    k=4 n=202 H=182 Z=172 Cwidth=88  L=0 R=11 decimal_width=2625
    k=8 n=394 H=350 Z=328 Cwidth=124 L=0 R=23 decimal_width=4569

These finite replays corroborate the known front balance and are not used to infer arbitrary k. The 24-clock concrete edge is parameter-uniform by exact repeated physical loops, not finite extrapolation.

## 4. Remaining constructive gate

A successful SCC class containing the split must either allow the distinguished C resource to grow without a fixed bound and prove its own whole-word invariant, or include contact transitions that are safe and return to a resource-nondepleting ordered class. The finite-ray exit theorem gives an exact way of distinguishing pumpable escape edges for a proposed finite collection of correlated templates. It does not supply a closed nonempty language. No actual positive decimal Lychrel seed is proved. Local lean and lake executables were absent; Serotine returned AGENT_LIMIT. The GitHub checkpoint is separate from main; no other agent stopped and no Work/Codex used.
