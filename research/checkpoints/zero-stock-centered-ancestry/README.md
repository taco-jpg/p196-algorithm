# Zero-stock centered ancestry: exact all-width common-future certificate

Status: paper proof of a sufficient certificate, with independent original-integer controls. No accepted existence witness, no new Lean kernel receipt. Original operation throughout: T(n)=n+reverse10(n). Source definitions: lean/P196/Foundations/LychrelDigitSums.lean. This is a complement to the earlier polynomial-common-future-rigidity checkpoint, not a new classification of adjacent-width collisions.

## 1. The obstruction to using equal-next aliases alone

An ordinary integer safe vertex is a positive nonpalindrome. Join vertices by the genuine T edges whose endpoints are both safe. If all forward paths from vertices of a connected component eventually hit a palindrome, their first palindrome is the same: for each edge the first terminal agrees, and hence it agrees along every finite undirected path. Because T(n)>n for n>0, every vertex is below that terminal, so the component is finite. In particular, it is enough to construct a chain of safely common-future roots with unbounded widths. Independent equal-next aliases at each width do not provide that chain.

Existing CrossWidthCollisionStates/Classification.lean already covers the adjacent-width raw collision classification. A control of the genuinely width-changing kind is the following, m>=1. Repetition is string repetition:
    x_m = 99 7^m 0^m 02
    y_m = 109 8^(2m-1) 900
    T(x_m) = T(y_m) = z_m = 119 7^(2m-1) 801.
The raw folded full words are
    (11,9,7^(2m),9,11)
    (1,0,18,16^(2m-1),18,0,1).
Both seeds are canonical and nonpalindromic; the latter has the actual odd center 8. For x, low-to-high normalization gives 1,0,8, then 2m-1 sevens,9,1 and overflow1. For y it gives 1,0,8, then 2m-1 sevens,9,1,1 without overflow. Both common targets have unequal outer-near digits (second digit 1 versus penultimate 0). These are adjacent-width edges, but the ranks depend on m and this is not a common-component construction. z_1 has a palindrome at clock9. A centered insertion attempt based on z_1 below rejects at the transition from clock2 to3.

## 2. Zero-stock anchor theorem

Use decimal words written MSD first. A pump state consists of (A,U,C,V,B), where A and B are fixed literal caps of equal length m>=1, A starts nonzero, U and V are fixed p-digit words, p>=1, and C is either empty or a single digit. Its genuine integer family is the word
    W(k) = A U^k C V^k B, k>=0.
In particular W(0)=ACB has no required stock; it is an actual finite base seed, not an artificial or limiting center. No leading or trailing digit of W(k) is silently changed. If A != reverse(B), every W(k) is nonpalindromic since the same mirrored outer mismatch is retained for all k.

For a low-to-high raw digit list Q and carry c in {0,1}, let N(Q,c) be the string of output digits (LSD first) and outgoing carry of the genuine base-ten column normalization. In a column q the digit is (q+c) mod10 and the next carry is floor((q+c)/10). All raw values are 0..18. Put
    P = reverse(B) + A      (componentwise digit sum),
    H = reverse(V) + U.
The complete low-to-high raw list for W(k) is exactly
    P H^k J reverse(H)^k reverse(P),
where J is empty if C is empty, otherwise [2*C]. This includes all columns and the true center. Compute
    (b,l)=N(P,0),
    (c,h)=N(J,l),
    (a,g)=N(reverse(P),h),
and
    (v,l1)=N(H,l),
    (u,h1)=N(reverse(H),h).
Require l1=l and h1=h. These are the two exact boundary-carry guards, including the cases when l != h. By induction on k, inserting k copies of the low and high blocks preserves both seam carries, the actual center, the upper exterior and the final overflow. Define A'= (digit1 if g=1 else empty) ++ reverse(a), B'=reverse(b), C'=c, U'=reverse(u), V'=reverse(v). Then the exact normalized canonical output, before recentering, is
    A' (U')^k C' (V')^k B'.
It is canonical because the k=0 output is T(W(0))>=W(0)>0, and its leading cap remains unchanged for every k. The caps have lengths m+g and m. The true width grows precisely by g.

For g=0 this is already another centered pump state. For g=1 the following exact word commutations allow recentering (R denotes one right rotation):
  * Even -> odd: write A'=A0 alpha where alpha is its final digit. Require the last digit of U' to be alpha. Then alpha (U')^k = R(U')^k alpha for every k, by the word identity at k=1 and induction. The new state is (A0,R(U'),alpha,V',B').
  * Odd -> even: let C'=delta. Require the last digit of V' to be delta. Then delta (V')^k = R(V')^k delta for every k. The new state is (A',U',empty,R(V'),delta B').
These conditions are also necessary for these particular recentering commutations: use k=1 and compare the final digit. This is not claimed as necessity for arbitrary alternative decompositions.

Thus every accepted transition is the identity T(W(k))=W_next(k) for ALL k>=0, with canonical decimal integer arithmetic, actual width, actual center and both actual seam carries. Induction over any finite trace yields exact all-width trajectories. If each base state's exterior mismatch is nonzero, every intermediate physical clock is safe for every k. The proof never requires a positive length of initial periodic stock or a uniform upper bound on the clock count in terms of the initial width. In particular it can check arbitrary long postcontact traces where the anchor has zero stock; it rejects if a guard is lost.

## 3. Multi-clock common-future edges and positive-shift cycles

For a pump state S, define S[d]=(A U^d,U,C,V,V^d B) for integer d>=0. Its word at k is exactly S(k+d). This recentering does not change its true parity.

Let P and Q be two root pump states (same stock period), and compute accepted safe traces to clocks a and b respectively, giving states P_a and Q_b. If P_a=Q_b[d] as literal five-tuples, then
    T^a(P(k)) = T^b(Q(k+d)) for every k>=0.
For negative d, check P_a[-d]=Q_b instead; this gives the same identity for k>=-d. The equality is a sufficient, exact check, not a heuristic comparison of bulk patterns. In particular a folded-K identity may be used only after advancing to an actual equal safe integer or an additional genuine common step; equality of formal shadow words alone is not accepted by this checker.

Take a finite directed cycle of root types with such edges, with signed shifts d_i and positive sum D. Each edge may have a different pair of clocks; no common growth calendar is required. Choose k0>=0 so all partial sums k0+sum_{i<j} d_i and k0+sum_{i<=j} d_i are nonnegative. Then each complete traversal connects the genuine root P(k0+jD) to P(k0+(j+1)D) by finite safe common-future paths. Every traversal is legal, since D>0. Their widths increase by 2pD per traversal. By section 1, P(k0) has no palindrome on its orbit. This would prove DecimalLychrelExistence for a finite explicit seed, not merely a family with unbounded independent safety horizons.

For one root type this specializes to P_a=P_b[d], d>0. Width equality forces a>b (every genuine step increases width by 0 or1 and the width difference is 2pd); moreover a-b>=2pd. The exact direct return at phase b follows. This is a finite certificate for any clock count, not a claim that a return exists. A multi-phase cycle is useful when equal-future alias changes create shorter certificates than a guessed single-root return.

## 4. Quantitative precontact rigidity (independent sufficient criterion)

There is a second exact finite-witness result for any initial one-stock decimal word A W^k B, |W|=p>=1, with fixed canonical leading cap A. Set c0=max(|A|,|B|,1). For clocks up to H and a sample width w0>=2(c0+pH)+p, use equal literal caps of length c_t=c0+pt and a middle periodic word of period p (the middle may be a truncated repetition). These caps and the periodic phase are independent of k as long as the initial width is at least the bound.

Proof by induction on t: since the raw middle is reflected against itself, its raw digits are p-periodic; the width residue modulo p is fixed across k. The column carry maps {0,1}-> {0,1} are monotone. Their composition over one period is a monotone self-map of a two-element ordered set, hence idempotent. After the first full block the carry state at each period boundary is fixed. Output digits in the remaining middle are periodic. Absorbing p digits into each literal cap covers the first nonsteady block and the optional leading growth digit (g<=1<=p); the new caps and the growth flag are independent of k. The width bound guarantees at least one whole period remains at every clock, and hence the high-cap incoming carry and all center digits are the true ones. A palindrome comparison of the fixed caps and one full reflected period is independent of k.

If any single actual safe equality T^a(P(k))=T^b(P(k+d)), d>0, a,b<=H, occurs in this domain, then it transfers to every sufficiently large k: equal lengths imply the same fixed difference in growth counts, the longer of the two cap lengths can be used on both sides, and equality of the entire cap and one whole overlapping period at the sample proves equality of all remaining repeated digits at every k. Every required physical safety test transfers in the same way. Width equality gives a>b; the transferred equality is an all-time directed return at phase b and proves existence. This is a quantitative strengthening of the earlier bounded-clock infinite-pigeonhole rigidity: one witness suffices, even with arbitrarily large selected H if its actual initial stock is long enough. It gives no result about collisions beyond this cone. Section 2 supplies a distinct zero-stock test for that regime.

## 5. Exact period-one centered guard law

For p=1 put q=U+V. If l=h=c, both outputs are equal to e=(q+c) mod10 and the next q is 2e. If l!=h, both fixed-carry guards require q=9; the two inserted output digits are 9 and0 and q stays9. If q is even, the only possible carry is c=0 for q<=8 and c=1 for q>=10. Writing q=2d, the next half-charge is 2d for d<=4 and 2d-9 for d>=5. Thus after a matched step the only possible scalar stock cycles are the fixed digits0 and9, the 1->2->4->8->7->5->1 cycle, and the 3<->6 cycle; a q=9 stock can persist only through opposite seam carries or collapse at a matched clock to 0 or18. At growth, section 2 additionally requires the exact real digit crossed by the recentering to equal the corresponding inserted digit. This is an analytic reduction of the guard alphabet for a zero-stock trace, not a claim of a realizable exterior itinerary.

## 6. Reproduction and limits

See centered_pump.py. Local Python controls: all two- and three-digit bases, all period-one inserted pairs, accepted local lifts 18,060, rejected guards 80,940; 54,180 independent original-integer comparisons at k=1,2,5, plus hand-picked flat/even-to-odd/odd-to-even controls at k=0,1,2,7,31. Every accepted comparison passed. These are local regression controls, not a finite orbit search and not the proof of all k (the carry/word induction is the proof).

For the adjacent-width control, root state (119,7,7,7,801) has accepted states at clocks0,1,2 with bases 1197801,2285712,4461534 and stock pairs (7,7),(5,5),(1,1). The transition to clock3 rejects because a true boundary carry changes. Also z_1 reaches 4964444694 at clock9. No attempt is made to infer infinite behavior from the other widths.

The requested positive-shift cycle has not been found. The new certificate is sufficient and deliberately rejects alternative recenterings or non-fixed seam carries; it is not a no-go theorem for arbitrary-borrow, general K rewrites or variable-time ancestry. Next mathematical target: obtain an actual safe zero-stock trace with returning stock pair and positive shift, or a multi-phase signed-shift cycle, using a physical K rewrite followed by a boundary-carry-preserving recentering. The precontact theorem explains why merely increasing the sample width or combining bounded timers without such a renewal cannot establish the desired component. No Lean 4.19 executable is available in this local environment; no sorry, admit, native_decide or kernel verification is asserted.
