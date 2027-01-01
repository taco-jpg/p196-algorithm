# Ordered carry-context erasure and growth-image cone — 2027-01-01

Status: **all-width paper obstruction and exact ordinary-integer controls; no perpetual class, no decimal Lychrel witness, no Lean acceptance.** Original reverse-and-add only. Reviewed main fd0aa9a1e03e252b1418e994033ee3c88cfee014, ordered-residue-signed-carry-potential and ordered-physical-growth-inverse-20270101. The supplied a703ee6... was not a resolvable commit through the GitHub API; no reliance on that object is needed. Lean 4.19 executable unavailable in this runtime.

## 1. Two consecutive ordered carry contexts can be prescribed independently and still terminate

A strict folded row has q_i in [0,8] or [10,18], with sign s_i=0 or 1, and an actual optional doubled center c (even 0..18). At strict sites both outgoing carries equal s_i, regardless of incoming carry. Consequently the *entire* two directional carry histories, including the actual width change and the center bit, are determined by the ordered signs (not merely their histogram).

Fix any m>=2, any source strict sign word s of m pairs with s_0=0, and any target strict sign word t of m pairs. Use either even width, or odd width with independently prescribed source/target center sign bits S,T. Require at least one source high, including the center if odd. This is exactly the nonpalindromic-output flat case on this strict source domain.

Construct the source pair coefficients
    p_0 = 1 if t_0=0, 5 if t_0=1;
    p_i = 10 s_i + 5 t_i (1<=i<m).
For odd width set c=10 S+d with d=0 if T=0; if T=1 use d=6 when s_(m-1)=0 and d=4 when s_(m-1)=1. All coefficients are legal, the actual center is even, and p_0>0. Realize an ordinary integer by high digit min(9,p_i), low digit p_i-min(9,p_i), and center digit c/2. Its outer digits differ (p_0 is odd).

The first step F is flat, because p_0<=5. For interior i the actual target coefficient is
    y_i=2(p_i-10s_i)+s_(i-1)+s_(i+1),
with s_(-1)=0 and the inward neighbor at the last pair equal to the reflected last sign for even width or the actual center sign S for odd width. At the exterior y_0=2p_0+s_1. These follow directly by normalizing the entire symmetric raw row with its actual binary carries. Thus y_i belongs to [0,3] when t_i=0 and [10,13] when t_i=1. The true odd center target is 2((c+s_(m-1)) mod 10), namely 0/2 for T=0 and 10/12 for T=1. The target is nonpalindromic: take the first source high (possibly center); at its immediately preceding low pair, the two normalized digits differ by one, since the outward high-side carry from the first high is 1 and the low-side incoming carry is 0.

Every raw coefficient of this target is in [0,3] or [10,13]. Its next normalization emits only digits <=4, including a possible actual new leading 1. Hence all mirrored digit sums of the next integer are <=8 and its subsequent reverse-and-add is a palindrome (no carry, full symmetric row). The constructed ordinary seed therefore terminates by time 3, with both times 0 and 1 nonpalindromic. This is a terminating lift for **every** ordered pair of strict source/target sign signatures of a genuine nonpalindromic F transition, at either true parity, unbounded width. In particular any forward class based only on the current strict carry-sign word cannot contain a strict F arrival and remain safe for all concrete representatives. Even retaining the preceding strict sign word, its actual F clock and parity does not fix the problem. This is not an assertion that every orbit visits such a transition, nor that a particular finer context class must terminate. Neutral-9 contexts, longer histories, exact magnitudes, and arbitrary noninvertible inequalities are not ruled out.

Residue refinement: if at least eight interior indices 1<=i<m-1 satisfy s_(i-1)+s_(i+1)<=1, independently add 1 to p_i at any subset of them. This preserves both complete sign histories and keeps y_i in the same small bands (2+neighbor sum<=3 or 12+neighbor sum<=13). Adding 1 changes the ordinary source digit sum by 1, so using 0 through 8 such sites realizes every source residue mod9; target residue is twice that residue. Hence adding the residue-zero restriction or any other digit-sum residue does not rescue the carry-only architecture on these contexts.

Example of the unbounded construction (one nine-digit instance): 190530060 -> 250565151 -> 402130203 -> 704161407, last palindrome.

## 2. Pivot: an actual growth-image ordered cone retains magnitude information

For a strict source with actual growth G (q_0>=10), set u_i=q_i-9s_i in [0,9]. In the notation of the existing ordered-physical-growth-inverse checkpoint, the two outgoing carries agree, so its two reduced variables coincide with u_i. Direct digit addition gives
    y_0=u_0,
    y_i=u_(i-1)+u_i (1<=i<m).
Even source has true odd target center 2u_(m-1). Odd source has one extra ordinary pair u_(m-1)+u_center, with u_center=c-9*floor(c/10) in [0,9], and no target center. These are real width+1 equations, not an imposed clock. In particular every interior y_i satisfies y_i<=y_(i-1)+y_(i+1) (also for i=1 because y_0=u_0); alternating interval sums in the ordinary interior cancel to two reduced endpoint digits with signs depending on interval parity: for EVEN interval length the endpoint difference is in [-9,9], for ODD length the endpoint sum is in [0,18] up to sign. For a prefix including y_0 the alternating sum is a single endpoint and has absolute value <=9.

Seek a self-renewing safety witness from this cone. If a G arrival has y_0<=8 and a strict LHL triple at an interior i with y_(i-1),y_(i+1)<=8 and y_i>=11, at least one of the low neighbors is >=6 by the cone inequality. The next actual clock is F. At that neighbor its outgoing carries are both zero and at least one incoming carry is 1 from the adjacent strict high, so its new coefficient is >=13. Therefore the F successor avoids both original Bad languages (all low, or exceptional 0/11), independent of the rest of the word and of the actual terminal. The G arrival itself has a high and its F successor is nonpalindromic. This is a value-sensitive, ordered, actual-history inequality rather than a weight-table search.

However the candidate cannot certify all-time safety: the fully physical strict-G root 970004 has arrival 1370083, q=(4,11,7), center0, and flat successor 5170814, q=(9,2,15), center0. It reaches the palindrome 5158778515 at time 9 via
    9351529, 18603068, 104633749, 1051970150,
    1562761651, 3124434302.
Thus one must retain a truly regenerative resource, not merely existence of a cone witness at a growth arrival. Opp9 inputs also break the simple nonnegative adjacent-sum cone and require the ordered inverse's signed defect variables. No globally closed positive class or bounded-root selector was found.

## 3. Exact controls and remaining target

Independent Python ordinary-integer checks: 53,844 pairs of source/target signatures (all m=2..7, all applicable true center bits) reproduce the construction, actual F width, nonpal times 0/1, all output digits <=4 at time 2, palindrome at time 3. Nine residue lifts reproduce all source/target residues. The G-cone counterexample is exact, checked through the first palindrome. These finite checks audit the algebra; the all-width proof is the displayed construction, not extrapolation from the controls.

Next direct existence target is an ordered, value-sensitive regenerative class at actual width crossings, using reduced-ray inequalities with true center and explicit Opp9 defect accounting; the single LHL cone witness is insufficient. No existence assertion.
