# No infinite one-digit insertion chain with two-clock coalescent gain

Let F(n)=n+rev(n) be ordinary decimal reverse-and-add. For a positive integer m, let I(m,b,p) denote insertion of digit b in its **actual** decimal word at any position p (including either end), with genuine output width len(m)+1. There is no infinite sequence of positive integers m_k satisfying

    m_(k+1)=I(m_k,b_k,p_k),
    F³(m_k)=F(m_(k+1)).

This is stronger than an end-append or fixed appended-digit obstruction. It does not exclude arbitrary variable-time or multiple-digit insertion schemes, or prove any palindrome hit. No palindrome assumptions are used. A constructive chain with all safe intermediate states would have yielded a fixed finite Lychrel root, since F(m_k)=F^(2k+1)(m_0).

## Elementary exact constraints

Since F(m)≡2m mod9, the equality gives 8m≡2(m+b) mod9, hence b≡3m mod9. The residue m mod3 is unchanged by insertion. Therefore throughout a chain every inserted digit is the same 3, the same 6, or one of 0/9.

Two integers of the SAME genuine width sharing F have the same folded raw word. Their difference of symmetric raw column words has zero positional value. The outer raw coefficient difference must be a multiple of ten by reducing modulo ten. If nonzero, it has absolute value at least ten, and its contribution at the highest position exceeds the entire possible interior offset (coefficients have absolute differences <=18, whose geometric sum is less than twice the next power of ten). Thus the outside raw sums are equal; subtract their two contributions, divide by ten and iterate, including the true single center. This proves same-width raw injectivity without restricting carries.

For two positive integers of consecutive widths L and L-1 sharing F, the longer raw head must be 1 and shorter 11. Indeed the shorter successor is below 2*10^(L-1), whereas the longer's outside raw coefficient is at least 1 and contributes that coefficient times 10^(L-1). This forces the longer raw head 1. The shorter raw head is therefore 1 or11 by the units congruence. If 1, all its interior contributions together give a total below 3*10^(L-2)<10^(L-1), contradiction. The widths used below are eventually >=7, so no low-width exception matters.

Let q be the true source outside raw sum. For F (flat) the next head is 2q+h, h the incoming high carry bit, and for G (growth) it is 1+q mod10. Two flat steps from head1 yield at most7. Two growth steps producing head1 must start at head9 (the first must produce10). The inserted word has width d+1, while F²(m) has width d,d+1,or d+2. If the insertion leaves the head unchanged, then FF would require source head1 and shorter F² head11 (impossible), GG would require source head9 and shorter inserted head11 (impossible). Thus exactly one actual growth occurs, and the source F² raw equals the inserted raw by same-width injectivity. If the head is unchanged, the only stationary head possibilities are FG with q=8 or9, or GF with q=17 or18. This follows directly from the head equations: a starting G at q9 forces GG and is excluded. In FG, G from the intermediate q=9 would yield10, which is not the source q<=9. Hence the equality gives q=9-h. In GF, q=2(q-9)+h, giving q=18-h.

## Exact two-clock stationary-prefix obstruction

Use ordinary input folded symbol q and true low/high carries l,h at the entered cut; let s be the high carry at the exited cut. Source emits u=(q+l) mod10, v=(q+s) mod10 and requires h=floor((q+s)/10). The low exited carry is floor((q+l)/10). For the intermediate row use L,H and exited high bit t similarly. Let d be the delayed high output digit in the clock that grows.

* FG: initial (l,h,L,H,d)=(0,0,0,1,1). Intermediate raw symbol is r=u+v. Its emitted digits U,V obey the actual same carry equations. Final raw symbol is U+d (G shifts the high side). The next cut state is (source low exit,s,intermediate low exit,t,V).
* GF: initial (0,1,0,0,1). Intermediate raw symbol r=u+d. Final raw is U+V; next cut state is (source low exit,s,intermediate low exit,t,v).

The companion checker enumerates the two high bits at each of three successive ordinary columns for every source raw triple. This is an exact NECESSARY physical prefix product allowing arbitrary legitimate inward ports; it does not assert a center completion. With stationary first three raw values, it finds zero paths for all four possible heads 8,9,17,18 and the indicated macro order. In particular, FG head8 has two first-cut states, four second-cut states and no third; FG head9 no second; GF head17 four second-cut states and no third; GF head18 no second.

Thus any insertion whose distance from BOTH ends is at least three is impossible: the first three raw sums are then unchanged, exactly one G is forced by the head, and the stationary-prefix exclusion applies. All further insertions must occur within the first two slots from some end (positions 0,1,2 counted from that end). This conclusion uses no assumption on the binary payload or width beyond having distinct ordinary first-three pairs.

## Constant inserted digit 3 or6

The first three ordinary MSD digits, and separately the first three LSD digits, eventually stabilize. Indeed assign weight 3-i to each slot i=0,1,2 occupied by a digit other than the fixed inserted digit. When inserting that digit at a slot within these caps, every affected old nonmatching digit shifts one position further inward (or drops out of the cap). The weighted number strictly decreases whenever the cap changes; otherwise nothing changes. The opposite cap remains unchanged because the genuine width is already at least 7. Both weights are nonnegative integers, so both caps stabilize after finitely many changes.

Their first three raw sums are then stationary for each subsequent chain link, which contradicts the exact prefix obstruction. This handles arbitrary mixed top/bottom insertions and all interior slots forced above.

## Binary inserted digits 0 or9: finite initial exceptions and constant head

Discard the finitely many clocks before the first prepending (if it ever occurs) and the first appending (if it ever occurs); also discard enough initial rows for width >=7. A prepended digit must be 9 because prepending zero would not increase genuine width. All later prepends preserve the leading digit. Every later append has both previous and new last digit in {0,9}. Any internal insertion preserves both endpoints.

For an insertion preserving the head raw sum, the FF/GG impossibility above applies. For an append that might change the head, write a for the current leading digit and b_old,b_new for the last digits in {0,9}. FF would require longer inserted head1, so a=1,b_new=0 and the old head is 1 or10; only 1 could take two flats, whose final head <=7 cannot be shorter head11. GG would require old head9 and shorter inserted head11, hence a=2,b_new=9 but the old head is 2 or11, contradiction. Thus exactly one G for every late link.

Moreover an append cannot actually switch the end bit. If b_old=9 the first clock is G, second F, and the final raw head is 2a+h, giving b_new=a+h>0 and therefore b_new=9. If b_old=0, the first clock cannot grow (only a=9 would allow this, and it would force the second clock to grow too), so the order is FG. A target b_new=9 would require final head a+9<=10 hence a=1, but the first flat from head1 gives at most3 and cannot grow next. Thus b_new=0. Later prepends preserve the leading digit, so the raw head of the whole remaining chain is constant. As before it is 8/9 with FG or17/18 with GF.

## Forced near-end cap graph, including variable bits

Every late insertion is confined to the first two slots of one end, as proved above. A vertex consists of the three outer MSD digits (first positive) and three outer LSD digits (LSD first), with their first-pair sum equal to the constant head. Digits are allowed to be ANY 0..9, not guessed binary at old preserved positions. For each side, slot p in {0,1,2}, and b in {0,9} (excluding leading insertion zero), update the selected digit cap by inserting b at p and keeping its first three entries. The opposite cap is unchanged at width >=7. Require unchanged head. Form the source and updated first three raw sums. There is an arc exactly when the appropriate exact two-clock prefix product described above admits those final three raw sums from those source three raw sums, with arbitrary admissible exiting carries. Every actual insertion chain has this necessary arc. No terminal relaxation can add an actual arc absent from this prefix graph.

The four complete finite graphs have the following exact sizes and successive greatest-live-set layers:

| head | states | arcs | live layers |
|---|---:|---:|---|
| 8 | 80000 | 4219 | 80000,3616,80,0 |
| 9 | 90000 | 1406 | 90000,1296,0 |
| 17 | 20000 | 854 | 20000,700,76,0 |
| 18 | 10000 | 52 | 10000,26,0 |

Every graph is acyclic after dead-end elimination and has no infinite path. The fixed three-column geometry is forced by the stationary-prefix proof, not an arbitrarily selected cap bound or horizon. This rules out the remaining binary chain and completes the theorem.

Reproduce: node h2-single-digit-insertion-obstruction.js . The checker also validates the prefix product against 16,700 exact ordinary integer two-clock examples with exactly one actual growth; these are diagnostics only. This is mathematical/computational proof, not yet Lean. It uses no new assumption on the original reverse-add map.
