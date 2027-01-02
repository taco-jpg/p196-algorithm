# Guarded signed quotient relay and uniform compensation failure window

2027-01-02. Independent mathematical/computational checkpoint, not a kernel replay or existence proof. Read d0c384a524a19522b45249c5908c39fd1d463bca, the stronger all-time impossibility ab8e8f8c4f91e66a97920d12c78124966c3d4a7a and mixed-sign budget 779ddc18422e743fc28ba3daa49cfd217cc6e9ec. The original all-T-nonnegative invariant has already been ruled out globally, so the constructive target here is an actual guarded renewal that tolerates its necessary violations.

## 1. New exact physical relay for every r>=100

Let K_r have ordinary decimal word 7512 0^r 2^r 4463, where the exponents denote repetition. Start the original integer iteration at N_0=11 K_r. At time t let K_t=N_t/11, and use the true product width L_t, padded quotient width M_t=L_t-1, multiplication carries c and signed addition carries b of d0c384. Define T_i=b_i+b_(M_t-i), m_t=min_i T_i and C_t=sum_i c_i.

The symbolic affine-run computation establishes, simultaneously for every integer r>=100:

* N_1 through N_44 are all nonpalindromic; C_t>0 for t=0,...,43.
* For t=3,...,41, m_t=0 on odd t and -1 on even t. Actual width growth is 0 on odd t and 1 on even t.
* Every one of the 19 negative-compensation growing transitions t=4,6,...,40 has output whose leading and units digits differ. Thus each exit is independently safe without requiring compensation, and the next source at t+1 restores all T_i>=0.
* From time 3 to time 41 there are 19 consecutive two-clock guarded relays; width increases from 2r+10 to 2r+29.
* The calendar is NOT an all-time invariant: at t=42, m_42=-1 despite no growth, and at t=43 m_43=-1 again. N_43 and N_44 remain nonpalindromic. This is the exact barrier to this specific alternating renewal, not a global exclusion of guarded renewals.

### Proof of uniformity

The accompanying verify.py stores each run of a digit or carry as a symbol and an affine length a*r+b. It never fixes a finite value of r to decide a symbolic transition. Every used run has nonnegative slope and positive length at r=100; therefore its positivity holds for all r>=100. To align two words, compare their current lengths by checking the slope and the value of their difference at 100, so the selected minimum is valid throughout the domain. The code aborts rather than choose a comparison which can cross.

For a constant raw column x and incoming carry c, the actual output digit and next carry are respectively (x+c) mod 10 and floor((x+c)/10), including negative signed carries. The scan consumes one exact column whenever the carry changes; when it is fixed, the rest of the constant run has identical output digit and carry. This is an induction over run length. Every consumed affine run remains positive and all operations have exact integer coefficients.

The product scan computes actual 11K via adjacent digit sums and binary carries, trims only leading zero runs, and establishes the correct padded quotient width. The signed quotient scan uses q_i=a_i+a_(M-1-i) and k_i=c_(M-i), with initial b_0=0, then computes floor((q_i-9k_i+b_i)/10). This is the exact recurrence already established in d0c384. It appends any actual leading carry and recomputes 11K'. Independently, the actual product digits of N are aligned with their own reversal and normalized by binary addition. The two results agree as affine words; no synthetic width calendar is assumed. The nonpalindrome test aligns the entire actual output with its reversal and checks a positive-length mismatch run, so even an isolated equality of affine lengths cannot invalidate it. T is computed pointwise using both aligned carry streams, with genuine central positions. C is an affine sum of actual multiplication carry lengths.

Consequently the finite symbolic calculation proves the displayed properties for all r>=100, not merely for sampled r. Finite literal regression independently evaluated all 44 transitions for each r=100,...,200 (4,444 transitions), matching the full output integer, signed minimum, exact multiplication charge, true widths and palindrome status. The 24,000 random exploratory proposals only selected this family; they have no role in the proof.

## 2. Uniform quantitative obstruction to long compensation-only phases

The previous six-digit proof ab8e8f8 only excludes eventual permanent compensation. Here the directed finite path refinement eliminates the need for an asymptotic growth/SCC argument and supplies a uniform finite bound.

For every positive N divisible by 11 of width at least 12, among ANY 260 consecutive original transitions at least one has T_i<0 for some 1<=i<=5.

Proof: adopt exactly the exterior projection and mod-9 residue detector proved in ab8e8f8. At depth k, P and Q are the actual high and low k-digit windows. D=10^k. For each allowed incoming binary carry e, F=P+rev_k(Q)+e, R=(Q+rev_k(P)) mod D; the new projected state is (F,R) if F<D and (floor(F/10),R) otherwise. Recover X=R*11^(-1) mod D and Y=floor(F/11). The aligned quotient prefix skew S_i satisfies T_i=b_M-S_i mod 9, and the range [-2,2] makes the nonnegative residues precisely 0,1,2. Require these for all i=1,...,k-1. A true path whose tested T_i are nonnegative always projects to a path of this finite graph, including exact growth and all possible hidden centers.

Instead of SCC filtering, repeatedly remove zero-indegree vertices in synchronous layers to obtain the incoming core. Then repeatedly remove zero-outdegree vertices in synchronous layers to obtain the two-sided core. If incoming removal takes a rounds, a genuine directed path of n edges has every vertex of its suffix beginning at index a in the incoming core, provided n>=a: each such vertex and its preceding vertex survive the previous round. If outgoing removal takes b rounds, every vertex except the final b vertices of this remaining path survives. Thus the central subpath has at least n-a-b edges entirely in the two-sided core. Lift every surviving state to all 100 extensions at the next depth; restrict edges to this lifted set. Every physical subpath with sufficiently many exterior digits lifts exactly.

The exhaustive enumeration has the following results (incoming, outgoing rounds are synchronous):

| k | Candidate vertices | Two-sided core | Incoming rounds | Outgoing rounds |
|---|---:|---:|---:|---:|
|1|90|26|1|0|
|2|2600|201|5|6|
|3|20100|713|11|20|
|4|71300|1023|22|25|
|5|102300|319|58|76|
|6|31900|0|36|0|

The total trim cost before depth 6 is 1+11+31+47+134=224. A path of 260 edges would leave at least 36 edges at depth 6, but after 36 rounds of incoming removal there are no vertices. Contradiction. This uses all 228,290 depth-tagged candidate vertices; no assumptions on a physical growth calendar, multiplication charge, periodicity, or center. In particular each sufficiently late interval of n transitions contains at least floor(n/260) violating clocks. The bound is not claimed sharp. This is a necessary restriction on compensation-only phases, not a claim that a violating clock hits a palindrome.

## 3. Scope and verification

No checked existence proof recovered from current repository history and issue search or public sources. The local environment has no Lean/lake executable. Core.lean is an uncompiled Lean 4.19 core draft for the fixed-carry run induction, affine monotonicity and path peeling; it does not formalize the complete symbolic data or graph enumeration. Python symbolic and literal checks and graph enumeration were executed in the agent container. The symbolic nonpalindrome refinement was separately executed across all 44 rows. Serotine authenticated but registration returned AGENT_LIMIT. No Work/Codex or paid credits used.

The constructive advance is the actual repeated guarded physical relay, which does not require the impossible strict global corridor. The open task is to renew the affine boundary payload across the flat negative-compensation failure at clock 42, permitting a variable schedule rather than extrapolating the finite alternating pattern. There is no all-time seed.
