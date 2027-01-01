# Paired absolute radix debt and multi-rate regeneration reader

2026-12-31 Pacific. **PAPER / exact arithmetic controls, NOT Lean-kernel-checked and NOT a decimal Lychrel existence proof.** Original reverse-and-add only. No new axiom or changed original definition. This extends the exact local ledger in [ControlledCapRadix](../renewal-closure-and-scalar-wall/ControlledCapRadix.lean) to jointly moving physical cuts, arbitrary carry-port types, and multi-rate source reconstruction. The previous hashes in the prompt are source blobs, not commits.

## 1. Exact physical strip identity (mixed ports allowed)

Use [original FoldedCarryTransducer](../../../lean/P196/FoldedCarryTransducer/Definitions.lean). All indices refer to ordinary pair positions in the actual input and output, in the exterior-to-center order. For a physical strip of m columns, write q_i in 0..18, low/high carry bits l_i,h_i at the m+1 cuts, and the actual pending high digit d_i on G. Thus a_i=q_i+l_i-10l_(i+1), b_i=q_i+h_(i+1)-10h_i are actual decimal digits, F emits a_i+b_i, G emits a_i+d_i with d_(i+1)=b_i. These are precisely Transition/emit; no independent local growth choice.

Let R_m=10^m-1 and
    D=sum_i (q_i-9) 10^i, E=sum_i (q_i-9)10^(m-1-i).
Define
    J_H=sum_i (h_(i+1)-h_i)10^i,
    J_L=sum_i (l_i-l_(i+1))10^(m-1-i),
    c_i=l_i+h_i-1,
    k_i=l_i+10h_i+d_i-10,
    j_i=10l_i+h_i-d_i-1.
The k,j quantities are used on G only, and k_i+j_i=11c_i.

Exact identities for the same physical m-column output:
    F: D'=2D+11J_H+c_0-10^m c_m
       E'=2E+11J_L+c_m-10^m c_0.
    G: D'=11D+110J_H+k_0-10^m k_m
       10E'=11E+110J_L+j_m-10^m j_0.

Proof: lo(a)=lo(q)+l_0-10^m l_m; hi(b)=hi(q)+h_m-10^m h_0. Summing the reversed-direction carry equations yields lo(b)-lo(q)=11J_H+h_0-10^m h_m and hi(a)-hi(q)=11J_L+l_m-10^m l_0. On F sum the two digit streams; on G use lo(q')=lo(a)+10lo(b)+d_0-10^m d_m and 10hi(q')=10hi(a)+hi(b)+10^m d_0-d_m. Subtract R_m (respectively 10R_m). Each displayed identity follows by expansion. These formulas also apply at mixed matched00/matched11 and noncanonical delays, provided the walk is genuine.

At normalized opposite-nine ports l+h=1,d=9l, all c,k,j vanish. The exact strip recurrence reduces to F: (D',E')=(2D+11J_H,2E+11J_L); G: (D',10E')=(11(D+10J_H),11(E+10J_L)). After any G both defects are divisible by 11 (10 is a unit modulo 11); subsequent F with opposite endpoints preserves that divisibility. Modulo 9 both clocks give D'=2D+2(l_0-l_m), at normalized opposite endpoints. More generally D'=2D+sigma_0-sigma_m mod 9 with sigma=l-h+g*d. This last projection agrees with the existing temporal-port charge; the bidirectional exact integer identities retain information that mod 9 discards.

## 2. Absolute two-radix coordinates, moving cuts, joint additivity

For actual strip [a,b) at time t define X=sum_(i=a..b-1)(q_i-9)10^i=10^a D and Y=sum_(i=a..b-1)(q_i-9)10^(-i-1)=10^(-b)E. These are unchanged by trimming/padding neutral-nine symbols at either endpoint. For movement across other coefficients, add their exact signed weighted entering/exiting contributions to the source below; never assign carries to artificial padding.

Put A_t=2 on F and 11 on G, B_t=2 on F and 11/10 on G. The exact recurrence is
    X_(t+1)=A_t X_t+u_t, Y_(t+1)=B_t Y_t+v_t.
Sources before any re-cutting:
    F: u=11 sum 10^i (h_(i+1)-h_i)+10^a c_a-10^b c_b
       v=11 sum 10^(-i-1)(l_i-l_(i+1))+10^(-b)c_b-10^(-a)c_a.
    G: u=110 sum 10^i(h_(i+1)-h_i)+10^a k_a-10^b k_b
       v=11 sum 10^(-i-1)(l_i-l_(i+1))+(10^(-b)j_b-10^(-a)j_a)/10.

Both sources are additive across consecutive intervals with a shared actual port, since the middle boundary terms cancel. This is an exact simultaneous multi-cap constraint: the same carry bits, delay and global A_t,B_t occur on both sides of each cut. It cannot be simulated by separately choosing F/G in different caps. The left radix is integral; the right belongs to Z[1/10].

## 3. Backward uniqueness and helical reconstruction

For an actual infinite orbit let G_t count real growths before time t, F_t=t-G_t, and initial actual decimal width N. Then |X_t|<10^(N+G_t) for any physical strip; |Y_t|<=1. Define M_t=2^F_t 11^G_t and H_t=2^F_t (11/10)^G_t. Hence |X_t/M_t| <= 10^N (1/2)^F_t (10/11)^G_t -> 0 and |Y_t/H_t| -> 0, for every genuine clock. No periodicity or bounded collar assumption. The sources, including exact re-cutting contributions, are bounded in the same way up to a constant, so the following sums converge absolutely. Telescoping yields the necessary exact identities
    X_0 = -sum_(t>=0) u_t/M_(t+1)
    Y_0 = -sum_(t>=0) v_t/H_(t+1).
These simultaneously recover the raw defect interval from its future carry-jump sources; they are not independent arbitrary integer orbits.

Suppose the genuine T-clock growth calendar repeats (F flats, G growths), and one candidate physical component has a scaled source profile u_(kT+r)=10^(sk)u_r, v_(kT+r)=10^(-sk)v_r for integer drift s with 0<=s<=G/2 (the latter bound is for an ordinary-pair component persisting in a finite decimal word). Set M=2^F11^G, H=M/10^G, U=sum_(r<T) (M/M_(r+1))u_r, V=sum_(r<T)(H/H_(r+1))v_r. The geometric sums force
    X_0 = -U/(M-10^s)
    Y_0 = -10^G V/(M-10^(G-s)).
At each block boundary (X,Y) scales by (10^s,10^-s). The same holds at every phase by restarting the series there. This is raw-profile recurrence recovered from source recurrence, rather than a return imposed independently on q. It is a necessary arithmetic reader, not a proof that the proposed source profile is physically attainable.

Pair injectivity: extend two finite profiles to the same width by neutral-nine padding. If their X and Y agree but the first differing coefficient at i has difference e, X equality forces e to be a nonzero multiple of 10. Y equality instead gives |e|<=18 sum_(k>=1)10^-k=2 (strictly less for a finite tail), contradiction. This proves raw profile recurrence up to translation by s for genuine paths with the stated source recurrence.

At center speed 2s=G the two denominators coincide. At fixed exterior s=0, the two denominators are M-1 and M-10^G. For distinct s and G-s, gcd of the denominators divides |10^s-10^(G-s)|; outside primes 2,5 it divides 10^|G-2s|-1. This directly couples the two radices and accumulated phase debt.

## 4. Multi-rate synthesis filter, permitting distinct growing stocks

An affine stock template with several wall speeds gives a finite sum of scaled impulses; for a uniform q=d run [a,b), X=(d-9)(10^b-10^a)/9, Y=(d-9)(10^-a-10^-b)/9. Thus mixed uniform stocks and local collars can be separated by their wall rates, not by assuming one fixed-width cap. Suppose u_(kT+r)=sum_j u_(j,r)10^(s_j k), v_(kT+r)=sum_j v_(j,r)10^(-s_j k), with distinct integral rates in [0,G/2]. Linearity and the absolutely convergent reconstruction give
    X_(kT)=sum_j x_j 10^(s_j k), Y_(kT)=sum_j y_j 10^(-s_j k)
where each (x_j,y_j) is given by the corresponding denominator formula above. Since X_(kT) is integral for all k, apply the integer-coefficient shift operator product_(i!=j)(S-10^s_i) to the sequence at k=0. It follows that
    x_j product_(i!=j)(10^s_j-10^s_i) is integral.
Similarly y_j product_(i!=j)(10^-s_j-10^-s_i) belongs to Z[1/10]. This is an exact denominator cancellation restriction even when the different rate components are not individually integral. Equivalently, a prime p not dividing 10 can cancel between different rates only to the extent permitted by the valuations of their rate differences. For integer U_j, M-10^s_j divided by its gcd with the rate-difference product must divide U_j. The reciprocal test is analogous after clearing powers of ten in V_j.

Example T=11,G=4 (arithmetic control only; not a proposal to return to the rootless P29 relay): M=1,874,048. Allow rates 0,1,2. The compulsory divisors for U_j from the left test are 1,874,047; 937,019; 936,974 respectively. For the reciprocal numerator after clearing powers of ten, the corresponding prime-to-10 compulsory divisors are 116,503; 234,131; 468,487. At rate 2 both unstripped denominators are 1,873,948. These filters are independent of stock magnitudes. They can be imposed before attempting a multi-rate source template, or used to recover the raw caps from finite impulse profiles. They are not a claim of impossibility for every source profile.

## 5. Actual head, terminal, and safety

For a true exterior, l_0=0,h_0=g,d_0=1 on G, not a free clock. For a complete path the exact original Terminal, terminalExtra and terminalCenter at its actual parity still must hold. The strip formula by itself does not enforce the true terminal or certify palindrome avoidance. Whole-word raw sums q_i are symmetric; if full original width is N then sum q_i 10^i = n+reverse10(n), and true G is equivalent to sum(q_i-9)10^i >= 1. This is a separate global consistency condition on proposed source histories. To get an actual seed, candidate source impulses must be reconstructed to a legal finite raw profile, realize a positive canonical seed, pass original full carry/terminal and safety checks at all template phases, and prove the next profile matches the same parameterized source recurrence for all admissible parameters. The denominator reader does not bypass these requirements.

## 6. Controls and next constructive step

The accompanying check.py uses exact Python integers/Fraction, 4,000 independent actual integer reverse-and-add controls with 60,000 strip tests, including mixed ports, both true center parities, all F/G center cases and telescoping of adjacent sources. Also reconstructs the actual known P29 exterior through two nested cuts, without assuming its center can be completed. F/G counts 1807/2193, even/odd 1990/2010, 32 sampled normalized opposite-G intervals. The reconstructed P29 cap X=-54995353768271463757702442268, Y=-17244883937347085435369050011/20000000000000000000000000000 at both cuts (only neutral padding differs). No new periodic exterior or all-time finite seed found.

Next constructive use: propose several different wall-rate impulse histories at a shared actual clock, apply the two simultaneous denominator tests, reconstruct candidate raw profiles and check physical carry compatibility and actual center, or switch to genuinely nonperiodic impulse histories and exploit the convergent pair series. Do not repeat the excluded indefinitely sustained P11/P53 Opp9 single-wire architecture. The missing result is a genuine nondepleting return of the joint physical profile, or an all-time nonperiodic source certificate. Lean 4.19/lake unavailable in this session; Serotine registration rejected at agent limit; no kernel-check claim.
