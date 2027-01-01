# Strict-source cloning and exact first-hit toll capacity

2026-12-31 Pacific / 2027-01-01 UTC. **Paper proof.** SourceCloning.lean is a
Lean 4.19 candidate for the non-residue cloning theorem, not a kernel-checked
receipt. No decimal Lychrel witness, no global basin upper bound, no claimed
separation of forward components.

All numbers are positive ordinary decimal integers, R is ordinary reversal
with leading zeros dropped, F(n)=n+R(n). A strict source has no positive
predecessor. Bad means an actual palindrome, including time zero.

## 1. Physical head gate, exact coalescence

For a canonical width L, use LSB-first digits d_i and q_i=d_i+d_(L-1-i).
With c_0=0, c_(i+1)=floor((q_i+c_i)/10), each c is a bit.
If c_L=0, q_0+c_(L-1)<10, so the next least digit is q_0 and the
next leading digit is q_0+c_(L-1). If c_L=1, the next leading digit
is 1 and the next least digit is q_0 mod 10. These are the only two
canonical width branches. In particular every positive F-output has head
a=1 or a=b or a=b+1, where a is its leading digit and b its units digit.
Violation certifies a strict source.

For L>=2 and 2<=q_0<=17, replace only (leading,units) by
(q_0,0) if q_0<=9; (2,8) if q_0=10; (q_0-9,9) otherwise.
Every digit is legal, the leading digit is positive, the endpoints differ
and the head gate fails. Every q_i, including the exact center when L is
odd, is unchanged. Numerically F(n)=sum_i q_i 10^i, so the replacement r
has F(r)=F(n), including every actual carry and any true overflow.
It follows that F^t(r)=F^t(n) at every t>=1. The seed r is nonpalindromic.

If q_0=1, the next head sum is 2 or 3. If q_0=18, the next
head sum is 9. Thus an orbit has a good head at least once every two
clocks. Since R(n)>0, F(n)>n and widths are unbounded. The ordinary
step increases width by at most one and never decreases it.
Consequently a safe tail gives arbitrarily wide strict-source Lychrel
seeds, using its actual finite states, not a limit of variable roots.

## 2. Stronger residue-99 preserving cloning

**Theorem.** Let n be a nonpalindromic positive integer of width L>=2
with 11|n and q_0 not in {1,3,18}. There is a strict-source nonpal r of
the same width, with F(r)=F(n) and r=n mod 99 (congruence).

Proof. If n already fails the gate, take r=n. Otherwise there are three
cases.

* Unequal ends, a=1: unless b=0 or 2 (excluded head sums 1 and 3),
  b>=3. Reverse n. Its new lead b>=3 and units1 fail the gate.
* Unequal ends, a=b+1: unless b=0 or 1 (excluded sums 1 and 3),
  b>=2. Reverse n. Its new lead b and units b+1 fail the gate.
* Equal ends a=b=h: 1<=h<=8, since 18 is excluded. Replace ends by
  (h+1,h-1); this violates the gate with a difference of 2 and preserves
  q_0. For odd width the two exponent parities agree, so the change is
  zero mod99 (10^2=1 mod99). For even width the outer change is +9 mod99.
  Nonpalindromicity with equal ends guarantees an unequal interior mirror
  pair. Move one digit unit from the larger member to the smaller; it is
  legal and preserves that pair's sum. Its change is either +9 or -9
  mod99 because its two exponents have opposite parity. If necessary
  reverse the entire original n first, which reverses the sign of this
  interior change, then make the outer change +9 and interior change -9.
  The two changes cancel mod99 and the center is untouched.

All reversals used here have a nonzero original units digit, so are
canonical same-width reversals. In every case reversal preserves residue
mod99: R(n)=10^(L-1)n mod99, and the factor is either 1 or 10; when it is
10 the difference is 9n, divisible by 99. All altered pair sums are exactly
preserved, so equality of true F-outputs is exact. The strict head gate
gives the nonpal property and no positive predecessor. QED.

For the exceptional head sums the exact update is
1 -> 2 or 3; 3 -> 6 or 7; 18 -> 9. Hence in any three consecutive
nonpal clocks at width>=2 there is a qualifying state. Every positive
orbit eventually becomes divisible by 11: it has some even width and
the reverse of an even-width integer is its negative modulo11, so the
next state is divisible by 11. Divisibility by 11 then persists for both
width parities. (The existing library gives the sharper time-six bound.)

Thus every eventual-safe orbit produces infinitely many distinct
predecessor-free Lychrel roots divisible by11, with unbounded widths and
with the exact mod99 residue of the corresponding orbit state.
If the orbit is in residue99=0, every clone is in residue99=0.
This does NOT transfer existence from a nonzero mod9 sector to 0.
The roots are pairwise incomparable in the predecessor order, but their
futures merge; they are NOT a family of disjoint forward components.

## 3. Exact killed first-hit toll law and effective equivalence

Remove every outgoing edge from Bad. Assign finite nonnegative toll tau(r)
to strict sources only (zero elsewhere). For every positive y define
recursively on integer value

    W(y) = tau(y) + sum_{x>0, F(x)=y, x not Bad} W(x).

Every summand has x<y, so each W(y) is finite and the recursion is exact.
Distinct immediate predecessor subtrees in this killed graph are disjoint:
a deterministic path cannot visit two different immediate parents of y
before reaching y. Expanding the recursion therefore counts each source
ancestor exactly once. For Bad p, W(p) is exactly the total toll of
strict sources with first palindrome p, including time zero. The first-hit
basins for different p are disjoint. This is the needed tree identity,
not an inverse-subinvariance inequality on antichains.

If sum_r tau(r) diverges but sum_{p Bad} W(p) is finite, infinitely many
strict sources do not hit Bad (since each toll is finite). Conversely, if
any Lychrel seed exists, Section 2 gives infinitely many strict-source
Lychrel seeds divisible by11. There is even a COMPUTABLE 0/1 toll supported
on those roots: fix one safe seed, compute its genuine orbit, and apply
the deterministic construction of Section 2 whenever it qualifies.
Membership of a proposed root of width L can be decided by running the
fixed orbit through width L until its width exceeds L; width never falls
and eventually exceeds L. Distinct widths give infinitely many distinct
marked sources. The exact recursion above is computable by finite search
over x<y, and W(p)=0 at every Bad p.

Thus positive decimal Lychrel existence is equivalent to existence of a
computable 0/1 source toll on predecessor-free multiples of11 with
divergent total toll and zero Bad capacity. This is stronger about the
permitted source support than the arbitrary-vertex formulation, not an
independent proof of existence. The reverse implication genuinely
constructs the toll from an already safe seed, so cannot be used as an
unconditional witness. In the residue99=0 sector the same equivalence
holds restricted to that sector.

## 4. All-width residue99 lower bound on Bad capacity

Here is a physical obstruction to a width/head/residue-only toll that
allocates the same weight to all digit splits.

For each k>=3 choose odd width L=2k+1, outer digits (lead,units)=(2,0),
center digit 0. At mirrored pair indices i=3,...,k-1 independently
choose any ordered digit pair whose sum q_i<=9. There are
sum_{s=0}^9(s+1)=55 choices at each such pair. The two correction pairs
at indices 1 and 2 have odd and even exponent parities respectively;
their mirrored positions have the same parity as their low index
because L is odd. Since 10^2=1 mod99, choose q_1,q_2 in [0,9] to satisfy

    2 + 10*q_1 + q_2 + sum_{i=3}^{k-1} q_i 10^i = 0 mod99.

This is always possible: the values 10*q_1+q_2 cover 0..99, so take
the least residue of the required correction and its decimal digits.
Use a deterministic legal split at each correction pair, for instance
low=q_i, high=0. All choices give distinct actual canonical integers
with 99|n, lead2, units0. There are exactly 55^(k-3) in this selected
subfamily. The gate certifies strict sources. Every q_i<=9 (center0),
so the first F step has no carry anywhere and is a true palindrome.
The original seed is not a palindrome.

Therefore any nonnegative toll tau with
tau(r)>=a_k on all strict sources of this width/head/residue has

    sum_{p Bad} W(p) >= sum_{k>=3} 55^(k-3)*a_k.

In particular width-polynomial per-source tolls and the per-physical-root
normalization a_k=19^(-k) based only on the number of pair-sum words
both necessarily give infinite Bad capacity, already at the first
step, even entirely in residue99=0. More generally a_k>=c*55^(-k)
on infinitely many k suffices for divergence. This is an all-width exact
lower bound, not a simulation. It does not exclude weights with actual
interior/digit-split conditioning, or weights such as 10^(-L) that are
small enough on this specific family. Nor does it duplicate the inverse
collision obstruction: it is direct first-hit source mass.

## 5. Remaining existence obstacle

The source equivalence now justifies restricting to strict sources
divisible by11 (or residue99=0 if that sector is the target) and selecting
tolls that actually depend on interior digit/carry histories.
The direct first-hit lower bound rules out an important unconditioned
normalization. Still missing: a divergent computable toll with a
summable global Bad capacity proved independently of a safe seed, or a
construction of an actual safe seed itself. The cloning antichain cannot
be substituted for disjoint first-hit endpoints. No all-time positive
existence claim follows.

Lean candidate check after building its original import:
    cd lean
    lake env lean ../research/checkpoints/strict-source-cloning-toll-capacity-20270101/SourceCloning.lean

The local runtime lacks Lean; no successful compilation or official
kernel replay is claimed. The residue-preserving proof, mass identity,
and counting obstruction above are paper proofs, not represented as
Lean-checked endpoints.
