# Asynchronous collar renewal: exact carry information balance

2026-12-31 Pacific. Research checkpoint, paper proof and independent arithmetic regression only. No Lean kernel check; no decimal existence claim. No bounded collar graph scan. The reported #966 comment endpoint returned 404; the accessible P34/p9 source was research/checkpoints/free-exterior-terminal-graph/README.md at main 6b6acb32e58cab7bed2a0c2ce2c182085b6e1d73 (source exterior 2fc9d0c703f444d666b487bfc129c7d5a1207022). The exact original definitions were read in lean/P196/Foundations/LychrelDigitSums.lean. This note does not assert that the reported Q_d/H data have been independently checked.

## 1. Moving seams are a representation gauge unless the physical stock changes

Let the ordinary folded pair word at clock t be P_t(u_t) C_t S_t(v_t), with optional actual center separately. The left and right anchored stock words are restrictions of prescribed semi-infinite rows, read from their respective physical boundaries. Suppose u_t >= a_t, v_t >= b_t, where a_t,b_t are prescribed minimum stock lengths. Move the cuts to those minimum lengths and absorb the removed left/right stock fragments into C_t. This gives the identical physical pair word, parity, true center, integer normalization, and all physical clocks. In particular the exact original orbit does not change. This proves that permitting arbitrary stock lengths above the same minima does not enlarge the set of possible physical orbits, provided the fixed-minimum formulation really allows every collar word and all physical edges. It is not an extrapolation of a bounded graph exclusion. Rephasing a primitive p-periodic anchored stock while retaining its entire first p letters also cannot change the anchored row: the two phases are then identical.

Consequently any substantive asynchronous extension must allow different anchored stock rows, release one of the anchor conditions temporarily, change the minimum domain, or exploit exact constraints on the nonperiodic collar itself. The reported bounded diagonal failure is not by itself an all-width failure.

## 2. Exact physical pair update

For a positive decimal integer of width N=2m+p, p in {0,1}, q_i is the sum of digits i and N-1-i, i=0,...,m-1 counted outside-in. If p=1 the actual center coefficient q_m=2d is even. For ordinary decimal carry c_j entering raw column j, set A_i=c_i, B_i=c_(N-i). The emitted digits are

L_i=q_i+A_i-10A_(i+1), R_i=q_i+B_(i+1)-10B_i.

These are ordinary decimal digits. A_0=0; B_0=g is the genuine growth bit. For even width A_m=B_m; for odd width D=q_m+A_m-10B_m lies in [0,9]. On F the new pairs are L_i+R_i, and the odd center coefficient is 2D. On G the first new pair is 1+L_0; the remaining nonterminal pairs are L_i+R_(i-1). Even-to-odd growth has true center coefficient 2R_(m-1); odd-to-even growth has final pair D+R_(m-1). The special one-digit growth gives pair 1+D. This uses original unpadded reversal.

Exact palindrome criterion for the *output* of one step: F is bad iff every q<=9 (including center); G is bad iff every q belongs to {0,11}. To prove F necessity, mirror equality gives c_i-c_(N-1-i)=10(c_(i+1)-c_(N-i)); each bit difference is in [-1,1], so both vanish. Combining the two reflected equalities makes c_j=c_(j+2), while c_0=c_N=0 and c_1=c_N=0. Thus every carry is zero. Conversely if all q<=9 no carry can begin. For G, mirror equality at the ends forces q_0=11. Inductively suppose the previous coefficient is in {0,11}; then its outgoing low carry and high outgoing carry agree with h=q_prev/11. The reflected output digit at the next column is h+c_(N-i); equality forces q_i=10c_(i+1)+c_(N-i). Since c_(N-i) is the outgoing carry of the other copy of q_i, the possibilities q_i=0,1,10,11 reduce to 0,11. Conversely q_i=11h_i gives output interior digit h_i+h_(i-1), which is symmetric by reflection, with both outer digits 1.

For any valid finite folded word choose high-side digit min(q,9), low-side digit q-min(q,9), and center q_m/2. With q_0>0 this realizes a positive integer. If all subsequent output steps are safe, the first output itself satisfies the original starting-value-inclusive IsLychrel. An odd coefficient in the initial row also directly certifies that starting integer is not palindromic. The accessible twelve P34 exterior rows each have an odd coefficient, so preserving the actual exterior rows suffices for safety, without assuming a particular periodic center.

## 3. Flat-clock injection: a genuine all-width bit ledger

Consider a collar block q=(q_0,...,q_(k-1)) strictly before the true center, all q_i in [0,18] except 9. The low entering bit a=A_0 and high exiting bit b=B_0 at the block's left cut are fixed. The high bit e=B_k entering the block from its right can be 0 or 1. Both values can be realized by actual tails: append a pair coefficient 0 or 18, and an admissible even true-center coefficient when needed. This does not claim that the two choices can be made independently along a given physical orbit.

Write h_i=1[q_i>=10]. The exclusion of 9 implies A_(i+1)=B_i=h_i for every i, regardless of the other carries. On F, the folded image y satisfies

y_i=2q_i+A_i+B_(i+1)-20B_i.

The map (q,e) -> y, with fixed a,b, is injective for arbitrary k. Explicit decoding starts with A_0=a,B_0=b and uses

B_(i+1) = (y_i-A_i) mod 2,
q_i = (y_i-A_i-B_(i+1)+20B_i)/2,
A_(i+1)=B_i.

The last reconstructed B_k is e. Hence every nonempty finite set S of no-nine words of the same length with the fixed left ports has exactly 2|S| distinct F outputs when both terminal bits are admitted independently. This is an exact integer identity, not a claim of entropy production for a single deterministic physical orbit.

## 4. Growth aliases and an all-width necessary information budget

For q !=9 define f(q)=q-9*1[q>=10]. Its only two-way aliases are {j,j+9}, j=1,...,8. For G in the interior of a no-nine block the exact identity is y_i=f(q_i)+f(q_(i-1)) for i>=1. At the leftmost position, if the preceding fixed head pair Q !=9, the identity is

y_0 = A_0 + Q - 10*1[Q>=10] + f(q_0).

Thus y determines the entire f-word successively, and each fiber has at most 2^k input words. If the preceding pair is 9 instead, the two ranges for q_0<=8 and q_0>=10 are disjoint: y_0=q_0+A_0+9 or q_0+A_0-10 respectively. The first letter is then recovered exactly; the rest of the alias-word reconstruction is unchanged. The input high bit at the right endpoint does not enter these k output pairs on G. Let M_t be the actual maximum growth fiber on the candidate language, including any exact metadata/rebasing multiplicity. Then |S_(t+1)| >= |S_t|/M_t on growth if output words are retained without loss. In particular M_t<=2^k for the unre-based no-nine block.

For an arbitrary sequence of lengths, assume a universal-tail contract (every permitted terminal carry bit is admitted at every F), no-nine input blocks, fixed left ports per clock, and information-preserving rebasing (no two distinct updated words identified by the cut operation; any metadata counted explicitly). If S_t is the full family of possible collar words of a given length k_t, iteration gives

log2 |S_T| >= log2 |S_0| + #F - sum_G log2 M_t.

Allowing several lengths or a bounded number of phase labels only adds the corresponding count to the storage upper bound, not to the injection proof; one must track any actual loss of labels explicitly. For a fixed GFFF calendar, #F=3T/4+O(1) and the entire finite folded word has at most k_T<=k_0+T/8+O(1) available pair positions (one new pair per two growths). Consequently, using |S_T|<=19^k_T,

sum_G log2 M_t >= (3/4-log2(19)/8)T-O(1).

In particular, any such all-width contract in which all G maps are injective fails, even with unbounded nonperiodic collars. The necessary asymptotic mean loss is at least 3-log2(19)/2 = 0.876036... bits per growth. If the rebase deletes r unknown cells, divide the lower bound by at most 19^r at that step (or account for the exact actual deletion fibers); reallocation of identical prescribed stock letters costs nothing. This is a scoped obstruction to the independent-tail abstraction, NOT to actual correlated tails, nine runs, arbitrary clocks, phase-adaptive rebasing, or the requested general existence.

For a one-cell universal-tail shield the no-nine restriction on F is forced: keeping a fixed physical head on F forces its right input B_0 to one value, because the high emitted digit of the last head pair differs between the two incoming bits. A sole buffer 9 transmits the arbitrary right bit, so is impossible at F; all allowable q then lie on one side of 9. Each F doubles the state set. At G every non-nine q maps by the preceding formulas with at most two-way aliases. If q=9 is allowed on G, choose its right bit so its output is outside the range of the non-nine cases: for preceding pair Q!=9, choose bit 1 if A_0=0 (relative value 10) or 0 if A_0=1 (relative value -1 after subtracting A_0); for Q=9 choose bit 0 if A_0=0 (output 18) or 1 if A_0=1 (output 0). Hence each G has image size at least ceil(|S|/2). Three F followed by one G increase cardinality by at least four, impossible indefinitely in a 19-symbol buffer. This rules out one-cell memoryless arbitrary-tail insulation for the P34 calendar, not arbitrary actual tail dynamics. A fixed two-cell all-no-nine buffer also fails by the general bound (8/4 growth per macro).

## 5. Constructive next target: correlated tail messages with variable-time renewal

Do not infer a common future from a uniform one-sided quotient lift. Replace the arbitrary-tail assumption by explicit temporal messages reconstructed from actual adjacent columns. On three consecutive F clocks, a non-nine one-column block with left traces A_s,B_s and right incoming trace e_s satisfies

q_(t+3)=8 q_t + 4A_t+2A_(t+1)+A_(t+2)
          -20(4B_t+2B_(t+1)+B_(t+2))
          +4e_t+2e_(t+1)+e_(t+2).

Thus, given the actual end coefficients and left traces, the three right bits are uniquely determined: the difference must be in [0,7] and its binary digits are the chronological incoming bits. Intermediate q values must still be non-nine, on the correct side of nine, and in [0,18]. This is an exact variable-width port contract, not a free choice of 3-bit symbols. At G, track the f-alias choices and the predecessor emitted high digit; at the last column impose A_m=B_m for even width or the actual center digit equation for odd width. This allows the right stock to be released and replaced by an evolving true terminal, rather than silently importing a separately chosen right-hand carry history.

A concrete sufficient renewal would have finitely many mode-dependent identities for nonempty collar words xw, of the form U_alpha(xw) -> U_beta(phi_(alpha,x)(w) v_(alpha,x)) in a positive number T_(alpha,x) of ORIGINAL steps. Here U includes both real ends and the actual center, phi is a length-preserving word map, and v is nonempty. Require all intermediate clocks exact and safe, all word lengths in their domain, exact physical length difference equal to the number of genuine growths, and every successor in the corresponding domain. Induction on macro count then produces a positive finite seed and all ordinary clocks (macro times diverge). Such identities can be proved by columnwise carry concatenation and true terminal checks; no enumeration of increasing fixed collar widths is needed. At present no compatible set of identities, nonempty closed initial word, or finite seed has been found. This is the outstanding existence obligation, not a claimed invariant.

## 6. Verification and limits

Independent Python replay (deterministic RNG seed 196) checked 20,000 actual integer steps of widths 1..120 against direct n+reverse(n), including both palindrome criteria and exact parity/center, and 20,000 random no-nine blocks of lengths 1..99 against the explicit F inverse and G alias-word inverse. All passed. These are equation regression tests only, no cap scan or mathematical proof by testing. No Lean 4.19 toolchain is available in this chat. Serotine registration returned AGENT_LIMIT; no bypass attempted.
