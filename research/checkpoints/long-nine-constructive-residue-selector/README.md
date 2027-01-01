# Constructive long-nine residue selectors and an F-compatible switch gadget

These are exact samefolded-representative selectors for original
decimal reverse-and-add. They do not change the actual next number.
The second construction also produces an actual flat predecessor
through a physical switch word. Neither is an all-time or bounded-root
proof.

## Full residue selector with thirteen stock repetitions

Let \(n\) have true decimal width \(L\), and let its ordinary folded
raw sums have a contiguous internal interval of at least \(13r\)
symbols equal to nine. It is internal so neither true leading
digit nor center is changed. Put \(M=10^r-1\),
\[
 w_i=10^i-10^{L-1-i}\pmod M.
\]
A raw-nine pair allows any low split digit \(0,\ldots,9\), with
complementary high digit \(9,\ldots,0\). Relative to the baseline
low digit zero, its contribution to the numeral is that low digit
times \(w_i\). All such choices retain the true width and all
folded sums, so their original numerical next is identical.

All attainable residues are in the coset \(n+g\mathbb Z\bmod M\),
where
\[
 g=\begin{cases}99,&L\ \text{odd and }r\ \text{even},\\
 9,&\text{otherwise.}\end{cases}
\]
This is necessary from the weights. To prove sufficiency, use
the exact identity
\[
 w_{i+1}-10w_i=99\cdot10^{L-2-i}\pmod M.
\]
Take any desired residue in the coset. From the baseline of
all low stock digits zero, subtract its residue. For odd \(r\)
the gcd of \(99\) and \(M\) is 9. For even \(r\) it is99.
When \(L\) is odd, every difference of two splits is divisible
99. When \(L,r\) are even, \(w_i\bmod11=\pm2\), so at most
ten additional copies of a single weight make the needed
difference divisible99. Now solve \(99t\) equal to the
adjusted difference modulo \(M\) by the extended Euclidean
algorithm, using \(0\le t<M/\gcd(99,M)\).

Write \(t\) in \(r\) decimal digits. Each digit contributes
through the identity above one coefficient \(-10t_j\) and
one coefficient \(t_j\) to weight residues; hence every
resulting coefficient is between \(-90,9\). Adding 90 to
each residue leaves the sum unchanged, since the weights
over a full cycle sum to zero. Restore the at most ten
single-weight correction. All coefficients are now between
0 and109. Each residue occurs at least 13 times in the
stock, with capacity \(13\cdot9=117\); distribute its
coefficient among those actual split digits. This proves
surjectivity onto the coset for every permitted width and rank.

In particular an actual \(n\) divisible99 admits a samefold
representative divisible any \(10^r-1\) with such a stock.
This is a residue/representative choice, not a genuine
change of future trajectory.

## Flat-predecessor-compatible switch gadgets

On a physical F source, a path through a raw-nine output
stock can use the four source cut states \((l,h)\):
\[
 00\xrightarrow{q=4,\text{low }4}01
 \xrightarrow{q=14,\text{low }4}11
 \xrightarrow{q=14,\text{low }5}10
 \xrightarrow{q=4,\text{low }5}00.
\]
There are also loops at 01 (source \(q=9\), emitted low9)
and 10 (source \(q=9\), emitted low0).
Every emitted ordinary raw sum is nine. These local
conditions are obtained directly from the two physical
addition carries. Suppose the original F source has an
internal Opp01 nine wire, so the seam is 01 at either end
and exterior/true terminal are already valid.

Two length-five paths beginning and ending 01 have
source words \([14,14,9,4,4]\) and \([9,14,14,4,4]\).
Their emitted low digits are respectively
\([4,5,0,5,4]\), \([9,4,5,5,4]\), and their high
digits are the complements. Replacing the first path by
the second changes the emitted numeral by
\[
 5w_i-w_{i+1}+5w_{i+2}
 =495v_i,\qquad v_i=10^i-10^{L-3-i}\pmod M.
\]
Both paths contain strict high and odd raw sums; the
predecessors are genuine nonpalindromes. The replaced
segment has precisely the same exterior physical carry
ports and preserves the original F and true center.
The emitted row is also nonpalindromic (raw-nine pairs
cannot be palindrome digit pairs), and its raw folded row
and actual next are identical for all gadget choices.

For every \(r\), one batch of \(r\) disjoint gadgets can
have start positions covering each residue exactly once:
use stride five if coprime to \(r\); otherwise use five
subrounds of \(r/5\) gadgets, separated by one legal 01
loop each. Batch length is at most \(5r+4\). Use 110
batches, within \(1000r\) cells, filling remaining wire
with 01 loops. Starting with all first variants, toggles
supply any coefficient \(0,\ldots,110\) of \(495v_i\)
at each residue.

Let \(g_v\) be 9 or99 according to the same parity rule
above. The attainable coset via this fixed batch structure
is exactly the baseline plus \(\gcd(M,495g_v)\mathbb Z\).
Indeed the necessary divisibility is direct. For sufficiency,
use
\[
 v_{i+1}-10v_i=99\cdot10^{L-4-i}\pmod M.
\]
The gcds \(\gcd(M,495g_v)\) and \(\gcd(M,49005)\) differ
at most by factor11. If they differ, \(L\) and \(r\) are
even and a single residue weight divided by the first
gcd is nonzero mod11, so at most ten toggles adjust the
difference to a multiple of the second gcd. Solve the
remaining \(49005t\) congruence. Decimal expansion of
\(t\), the identity above, and the uniform shift90
produce binary-toggle counts in \(0,\ldots,109\),
within the 110 occurrences. All copies of each gadget
remain actual F paths with the same entry and exit ports.

Thus one can adjust the residue of an F-image
representative while retaining a genuine finite
one-clock ancestor rather than merely an arbitrary
digit split. This is same-width ancestry, not a
recursive width-decreasing cover; the additional G
inverse/terminal renewal remains open.

Standalone exact checks (independently replayed):
\`node selector.js\` — 756 raw-nine residue cases,
ranks1..50, both width parities, exact same-next.
\`node flat-gadgets.js\` — 66 cases, stock up to22000
ordinary pairs, genuine F on every selected source,
two extra-mod11 corrections, exact same-next of the
target. Tests illustrate the constructive proofs above.
