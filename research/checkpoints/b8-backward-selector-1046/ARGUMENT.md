# Backward T6/R3 obstruction and neutral mixed B8 inverse family

Agent 1046. Analytic checkpoint, 2027-01-01. **Not an existence proof; not Lean-accepted.** The supplied commit 76b04888ad0218cc428db70ac7cab8cd28d09009 returned 422; the raw configurations in the request are used directly. Local Lean executable and repository checkout unavailable.

## Original arithmetic and prefix inverse

For a genuine canonical decimal integer n of width L let q_i=d_i+d_(L-1-i) in most-significant-first order. Thus q is symmetric, q_0>=1, every q_i<=18, and the odd central coefficient is even. The actual next integer is val(q)=sum q_i 10^(L-1-i). Normalize from the true least-significant digit with incoming carry 0, carries in {0,1}; F means no growth, G means growth by exactly one.

A width-preserving inverse prefix has state (h,l)=(outgoing high carry,incoming low carry), initialized (0,0). At each target symbol v choose a source coefficient p in 0..18 (p>0 at head), and high incoming carry u in {0,1}, satisfying
    floor((p+u)/10)=h,
    (p+u)%10+(p+l)%10=v.
Next state is (u,floor((p+l)/10)).

For G, target head v is 1..10. Source head p0=9+v when v<=9, and p0=9 when v=10 (the carry-one boundary case). Initialize (p0,1,floor(p0/10)). At each further target symbol v, state (a,h,l) means previous source coefficient a, outgoing high carry h at a, incoming low carry l at current coefficient p. Choose p in 0..18 and u in {0,1} with
    floor((a+u)/10)=h,
    (a+u)%10+(p+l)%10=v.
Next state (p,u,floor((p+l)/10)).
These equations follow directly from the two actual addition columns; in G the leading carry shifts the high side by one. Dropping the final interior-port constraint only enlarges the inverse prefix set. Every actual predecessor with at least K ordinary pairs therefore occurs in the K-symbol enumerated prefix relation, irrespective of center, hidden body, or prior clocks.

### T6: absolute rootlessness, including the neutral residue

For [4,5,18] F inverse ports go (0,0) -> (0,0) -> (1,0) -> empty. For G, initial (13,1,1); after target 5 the possible states are (0,1,0),(1,0,0),(10,1,1),(11,0,1); none admits target 18. Thus no actual raw state of width >=7 starting [4,5,18] is the image of any positive integer. In particular every T6(k) (width 12k+11, true central raw 0) is rootless. No variable contact, cross-family arrival, or allowed Bad visits can overcome this. The odd-width representative residue is 16(k+1) mod11, so the mod11-neutral k=10 mod11 subfamily is also rootless.

### R3: arbitrary-clock depth obstruction

Start P0 = {[17,2,17,17,2]}. Let P_(i+1) be the union of the F and G inverse prefix sets just defined. Exhaustively applying the finite local carry equations gives cardinalities
    1,1,33,23,19,10,8,4,2,1,1,0
at depths 0 through 11. All arithmetic is on bounded coefficients/carries, not bounded physical orbit lengths. For target width >=21, a hypothetical 11-step ancestor has width >=10 because each addition grows by at most one. Every row has five ordinary pairs, so its prefix must belong to the corresponding layer. P11 empty is a contradiction. Any longer ancestor has an 11-step suffix and is excluded as well. This excludes all positive variable-time arrivals of depth >=11 into the pure R3 family (for width >=21), including arbitrary intervening palindrome visits and arbitrary source families. Width gain cannot exceed 10. For bounded root width this cannot provide unbounded R3 target width. It is stronger than a mod11 or fixed-clock obstruction and does not depend on a period assumption in the rest of the target.

## Constructive pivot: B8 exact neutral variable-tile GF inverse

Write A=[17,4,5,4,8,0], U=[17,13,14,4,8,0],
C=[8,12,9,9,12,8], B=[17,5,0,0,5,17].
For any k>=1 choose each of k tiles independently from {A,U}. For m=2k take half H equal to their concatenation with final zero removed, center raw 0, and full source p=H++[0]++reverse(H). For m=2k+1 with k>=0 take H=concatenation++[17,13], center raw 14, full source p=H++[14]++reverse(H). Both cases have true source width 6m-1, true odd center, and initial raw 17.

Exact G carry loop starts at (17,1,1), consumes target symbols 12,9,9,12,8,8. For A its successive states are
    (4,0,0),(5,0,0),(4,0,0),(8,0,0),(0,0,0),(17,1,1).
For U they are
    (13,1,1),(14,1,1),(4,0,0),(8,0,0),(0,0,0),(17,1,1).
Arbitrary concatenations therefore work. Even-m terminal after (8,0,0) uses actual center 0; high incoming carry 0 and last output 8. Odd-m terminal after (13,1,1) uses actual center 14; high incoming carry 1 and last output 9. The exact G target is C^m with its actual even width 6m. The F tile C->B has carry ports
    (0,0),(1,0),(1,1),(1,1),(1,1),(0,1),(0,0).
These repeat with true outer zero ports. Even m closes at (0,0); odd m at (1,1) after first 3 symbols. Thus G,F produce exactly B^m, with all carry/center equations physical.

For p choose actual representative by assigning high digit min(9,p_i), low digit p_i-high, and actual center digit c/2. This is canonical (head9, tail8), positive, and nonpal. Every representative with this p is 0 mod11 because each tile has alternating charge22 and odd-m central cap charge 17-13+7=11; even-m final partial tile has charge22. Every intermediate state is nonpal: p has odd 17, C has odd 9, B has odd17. Hence this is a true safe width-decreasing inverse from B^m at the raw/coalescence level, not merely a relaxed port witness.

Whole integer formulas: let X=10^(6k), L=val(concatenated selected tiles), R=val(reverse(concatenated selected tiles)). Individual tile values are 1745480 and 1844480; reversed values 84557 and 85547. If n0 is the actual representative, the next three actual integers are
    n1 = X L/10 + R,                       m even
    n1 = 100000 X L + 184547 X + R,        m odd
    n2 = 930028 (10^(6m)-1)/999999,
    n3 = 1750067 (10^(6m)-1)/999999.
These identities follow from raw concatenation and true decimal normalization; n1 has raw C^m, n2 raw B^m, and n3 is the common integer one step after the target. n2 is exactly m copies of decimal block 930028. The symbolic formulas keep arbitrary independent tile choices, not a fixed period or a finite-scout assertion.

## Remaining existential obligation

This supplies an unbounded family of actual neutral shorter predecessors, with 2^k possible tile choices and explicit whole-integer coalescence, but NOT a recursively closed selector. Roots currently have widths 6m-1 growing with m. To prove existence one must enlarge the mixed-tile class to a recursive cover with finite exceptional root widths and bounded cumulative Bad budget, or establish a different global invariant. Merely iterating the GF construction cannot work: its target is pure B and its source is a different odd grammar. The R3 obstruction above eliminates long-time contacts whose *actual head* returns to [17,2,17,17,2]; a deep-interior period-3 collapse is not such a return. The useful B8 lane therefore retains nontrivial head/center defects and arbitrary neutral tile choices. No all-time closure or finite root is asserted.

Verification: mathematical derivation; independently executed Python bounded-prefix certificate yielded the listed counts, empty T6, exact tile carries, and integer spot checks. No Lean4.19 strict compilation, official kernel replay, or axiom audit was available. No Lean acceptance claimed.
