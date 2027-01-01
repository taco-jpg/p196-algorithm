# Center-out inverse ancestry: affine-stock rigidity

Status: paper proof, not Lean-kernel checked. No decimal Lychrel existence
claim, no concrete successful return, and no assertion that arbitrary
nonregular inverse stacks are impossible. The specified #962 source
ce43d5af33c10556f7df53fa406a880181a6fda3 was not accessible from this
session (GitHub returned 422); this argument independently uses the original
decimal operation and does not rely on that source.

## 1. Exact calendar bound

Let d(n) be ordinary positive decimal width and S(n)=n+reverse10(n).
Then n<S(n)<2*10^d(n). Width never decreases and increases by at
most one. Call a preserving step F and an increasing step G.

Write a,b for the leading and units digits, s=a+b>=1. On F there
is no outgoing leading carry, so s<=9, the new units digit is s,
and the new leading digit is s+c for an inward carry c in {0,1}.
Consequently s_new=2*s+c>=2*s. Five consecutive F steps would require
the outer sum before the fifth to be >=16 and <=9, impossible.
Thus every run of F has length at most four. Every width occurs at
most five times in any positive orbit. Between two states differing
in width by Delta>=0, elapsed clocks are at most 5*Delta+4.

In particular, every true inverse segment F^r G F^s G has
0<=r,s<=4 (regardless of direction of reading). An affine r(k) or s(k)
defined for all nonnegative k must be constant. This does not exclude
bounded nonperiodic calendars.

For R fixed positive roots, their union of forward orbits has at most
5R distinct integers (and hence at most 5R folded states) per actual
decimal width. The bound holds even if the orbits are not safe. This
forbids independent inverse-stack branching producing an unbounded
number of distinct accepted words at a single width from those roots.

## 2. Physical folded update

Use outside-to-inside pair sums q_0,...,q_(m-1), each in [0,18], with
q_0>=1 and an explicit even end marker or an odd center 2z (0<=z<=9).
This encodes the true symmetric input column sums. It is realizable
by actual digits and determines the entire next integer, not just its
next folded state.

Let l_0=0 and, for j increasing,
 A_j=(q_j+l_j) mod 10, l_(j+1)=floor((q_j+l_j)/10).
For even width set h_m=l_m. For odd width, evaluate the real
center C=(2z+l_m) mod 10 and h_m=floor((2z+l_m)/10).
For j decreasing,
 B_j=(q_j+h_(j+1)) mod 10, h_j=floor((q_j+h_(j+1))/10).
The outer carry h_0 determines F or G. On F the new outside-in
pairs are (B_j,A_j), with center C in the odd case. On G the
new outer pair is (1,A_0), and for 1<=j<m the pair is
(B_(j-1),A_j). An even input becomes odd with real center B_(m-1);
an odd input becomes even with last pair (B_(m-1),C). The same
formulas are applied to ordinary digits and then summed to obtain
the next folded word. The one-digit exceptional indexing is
irrelevant below, where m grows. All carries are in {0,1}.
An output is a palindrome iff the two digits of every resulting
pair are equal. The true odd center imposes no additional equality.

## 3. Exact stock propagation, including G alignment

For a nonempty pair-sum block v of length p, each column's carry
map c -> floor((q+c)/10) is a monotone self-map of {0,1}. A
composition is monotone and hence is either constant zero,
constant one, or the identity. In all three cases it is idempotent.
This applies to both the forward traversal and reversed traversal
of the block.

Consider a physically valid folded word

    U_0 V_1^(a_1 k+b_1) U_1 ... V_j^(a_j k+b_j) U_j,

with a_i positive integers, V_i nonempty blocks of pair sums, U_i
fixed pair strings (U_j also stores the genuine end marker), and
k sufficiently large that every exponent is >=4. Fixed exponents
can be absorbed into the separators. There is at least one growing
stock. All the following claims are about the literal arithmetic,
not a projected local acceptance relation.

Across each repeated stock, the outward low-side carry after a
whole copy is fixed once the first copy has been traversed. The
low output of every later copy is the same. By composing these
idempotent carry maps with the fixed separators, the low carry
entering every separator, including the actual center, is constant
in k. The center evaluation is therefore constant. Apply the
identical argument in the opposite direction to the high carries.
The high output of every copy other than the innermost one is
uniform, and the final outer carry is constant in k.

On F, copies other than the first and last have uniform output
pairs. On G, a high output shifts one pair towards the center;
discarding one additional outer interior copy guarantees that
the shifted high output in every remaining copy is the cyclic
rotation of the same uniform high block. The low output is still
aligned. This accounts for the true one-digit shift, rather than
incorrectly deleting one pair per G. Fixed exceptional copies
and the finitely many shifted separator digits are incorporated
into new fixed separators. The true center is recomputed as in
section 2. We can conservatively discard three copies on either
F or G, moving a uniform copy into a separator when unnecessary.

Consequently, for each fixed t, there are fixed separators and
new blocks V_i,t of exactly the original lengths p_i=|V_i| such
that the actual folded state after t clocks has the same stock
form with exponents a_i k+b_i-3t, for all sufficiently large k.
The F/G calendar of those t clocks is constant for sufficiently
large k. This follows by induction, using the explicit boundary
and center calculation at every step. The actual output digit
pairs also have this form at each positive clock, with a block
over the digit-pair alphabet rather than the sum alphabet.
Therefore for each fixed t>=1, whether the actual output at
clock t is a palindrome is eventually constant in k.

The result is for a fixed t, not an unbounded time interval.
It makes no assertion that the transformed V_i,t are equal to
the original blocks.

## 4. Eventual equality of two affine-stock descriptions

Let L=lcm(p_1,...,p_j). Restrict to k=L h+r for any fixed
nonnegative residue r. In the reparameterized h, every block
boundary is an affine function of h whose slope is divisible
by L. This is true of all fixed-clock images from section 3,
and also of any fixed parameter translate h -> h+d.

Compare two such words (same set of possible block lengths,
or lengths dividing L). If lengths differ eventually they
cannot be equal infinitely often. Otherwise order the finitely
many affine boundary positions; their order is fixed for all
sufficiently large h. Each overlap between a segment from
the first description and a segment from the second has an
affine length. A nonempty overlap is eventually either a fixed
length or tends to infinity. Relative offsets in periodic
blocks are constant modulo their period, since all boundary
slopes are multiples of L. A fixed separator has fixed content
and length; an overlap with it is eventually of fixed size
and fixed offset. For an overlap between two periodic stocks,
comparison is periodic with period dividing L, so an overlap
of growing length agrees iff its first L positions agree
once its length is >=L. Those comparisons are independent
of h. The same reasoning includes explicit end markers.
Thus equality is eventually constant on the reparameterized
family. Infinitely many equalities imply equality at every
sufficiently large h. This proof is not a finite simulation.

## 5. Fixed-root ancestry cannot hide an affine-stock return

Theorem (rigidity, NOT an existence witness). Suppose all sufficiently
large members of a physically realizable affine-stock target
family W(k) from section 3 have genuine nonpalindromic ancestry
from a fixed finite set of R positive integer roots. This means
there is an actual orbit segment from some root to an actual
nonpalindromic representative of W(k), including all intermediate
clocks; no projected head gate is substituted for that premise.
Then there exist positive d,t and a threshold H such that for
every h>=H, W(Lh+r) maps to W(L(h+d)+r) in exactly t genuine
ordinary clocks, and all positive clocks of that block are
nonpalindromic. In particular a finite positive seed and this
uniform return would give all-time avoidance. This conclusion
does not supply the premise or a seed.

Proof. Restrict the targets to k=Lh+r. Put
P=L*sum_i a_i*p_i>0; the actual width increases by 2P per
unit h, with fixed parity. Choose one root and an actual safe
ancestry for each h. In every disjoint group of R+1 consecutive
parameters, two have the same chosen root. Their parameter
difference d is in [1,R], and their states occur in that order
on the root's deterministic orbit because widths strictly
increase between those targets. Section 1 bounds the elapsed
time t by 5*(2Pd)+4<=10PR+4. Both d and t range over finite
sets. Infinitely many disjoint groups therefore exhibit the
same pair (d,t), yielding infinitely many exact equalities

    foldedStep^t(W(Lh+r)) = W(L(h+d)+r).

Moreover each of the t positive clocks is nonpalindromic on
all those segments. Sections 3 and 4 lift the folded equality
to every sufficiently large h and lift every one of the t
safety tests to every sufficiently large h. Take a maximum
of the finitely many thresholds, and choose a genuine safe
target at or above it. A folded word determines the entire
next integer by section 2; hence the conclusion is independent
of representative on every positive clock. Inductively apply
the t-clock block, advancing h by d each time. Initial safety
is given by the chosen target and all subsequent ordinary
clocks are covered. No external root or changing seed is
introduced in the induction. QED.

## 6. Regular target languages reduce to one stock

An additional exact obstruction to a genuinely branching regular
language: a fixed-root target language has uniformly bounded
cardinality at each folded length (at most 10R even when both
parities are counted). Every slender regular language is a
finite union of fixed words and languages u v* w. For completeness,
trim its DFA to productive states. A cyclic SCC with internal
branching has two loops at one vertex with distinct first
symbols; raise them to powers to make equal-length loops,
then arbitrary concatenations give exponentially many distinct
accepted words of a common length. Thus each cyclic SCC is a
single directed cycle. A productive path through two distinct
cyclic SCCs likewise gives unbounded equal-length counts by
redistributing repetitions of their loops using the lcm of
their lengths. Determinism makes different exit times give
different accepted words. Therefore each accepting path
passes through at most one simple cyclic SCC; enumerate the
finite acyclic prefixes and suffixes and the entry/exit
positions to obtain u v* w. The end marker must remain fixed
because it occurs once and last in every valid folded word.
An infinite regular target language therefore contains a
one-stock family to which section 5 applies.

## Consequence for #962

An affine unbounded calendar is excluded outright; the true F
exponents have finite range. Affine growing target stocks,
even several correlated nonconstant stocks with different
linear growth rates, cannot serve as an intrinsically
nonstationary alternative to a bounded-time exact growing
return: successful fixed-root ancestry for them already
forces such a return. A genuinely different inverse-stack
route would need non-affine target geometry or a different
mechanism that proves actual safe ancestry without asserting
an affine or regular language of accepted targets. The theorem
does not rule out such a route. It also does not rule out
affine-stock returns themselves. No larger fixed-width
enumeration, numerical DP, or finite palindrome probe is used.

Unresolved: produce the genuine finite positive seed and
all-time proof. Lean 4.19 is not installed in this execution
environment; no kernel check is claimed. No custom axiom,
sorry/admit/native_decide, Work, or Codex is used.


## 7. Stronger pushdown-language rigidity (no slenderness theorem needed)

In fact the usual context-free pumping lemma suffices to extend
section 6 to **any infinite context-free exact target language**.
If such a language consists of physically valid folded target
words with safe ancestry from fixed finite positive roots, take
a word longer than its pumping length. The pumping lemma
provides fixed words u,v,w,x,y with |v|+|x|>0 and

    u v^k w x^k y

in the language for every k>=0. Neither pumped word can contain
an end marker: pumping zero or two copies would violate the
requirement of exactly one explicit terminal marker at the end.
At least one pumped word is nonempty. Absorb any empty pumped
word into its separator. The resulting language is an affine
one- or two-stock family with positive width slope and fixed true
center parity. Apply sections 3--5. It forces a genuine
uniform growing return with all intermediate clocks safe.

Thus a single pushdown automaton recognizing an infinite language
of complete accepted target words with fixed-root ancestry
cannot bypass the need for an actual affine-stock return.
This statement concerns the language of complete targets,
not merely a language of local control traces or an overapproximation:
such projected languages need not satisfy the ancestry hypothesis.
It also does not cover arbitrary multi-stack machines or an
external non-context-free filter coupling physical head and center.
No claim is made that a pushdown proof is impossible, only that
its successful target language would entail a direct return.

For background, the stronger standard slender-context-free
characterization as finite unions of paired loops is established
by Lucian Ilie, "On a conjecture about slender context-free
languages", Theoretical Computer Science (1994), publisher:
https://www.sciencedirect.com/science/article/pii/0304397594000425 .
That classification is unnecessary here; one pumped subfamily is
enough. No external computation or nonstandard axiom is required.
