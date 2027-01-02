# Exact nonpalindromic binary borrow-mask obstruction to a coefficient-width coalescence

**Scope.** This is an all-width finite graph exclusion for one exact arithmetic equation and one signed-oracle mask class, not a general reverse-multiple or coefficient-width theorem. It does not exclude other unequal-age bridges.

Let E be a positive decimal 0/1 word ending1. Let b_0...b_(d−1) be its ordinary digits read most-significant first, so E is the reversed borrow word of an anti-reciprocal signed polynomial Q of degree d. Require b_0=b_(d−1)=1 and existence of q_i∈{−1,0,1} with q_(d−i)=−q_i, q_0=−1,q_d=1, and actual borrow recurrence b_-1=0, b_i=[q_i−b_(i−1)<0], b_d=0. Put N=99E. The exact equation tested is
rev(f(N))=9N, equivalently f²(N)=f(10N).
If N is nonpal and the intermediate f(N) is nonpal, this would be a safe ×10 component link, useful for a signed-block oracle whose pal coefficient-width outputs are N and10N.

**Result.** Under the stated anti-mask condition no E that is nonpalindromic satisfies the equation. In particular there is no protected nonpal-mask bridge here. Palindromic masks (e.g. E=11 or110011) may satisfy it, and give familiar reverse multiples. The test is not a claim about arbitrary E, other output scalars, or any other equation.

## Actual widths and signed-mask admissibility

If t=digits(E), then 10^(t−1)≤E< (10/9)·10^(t−1). Thus N=99E has width w=t+σ with σ=1 or2, leading digit9 (σ1) or1 (σ2). Its units9 follows from E units1. The addition f(N) genuinely grows to width w+1 (outer sum≥10), first digit1. Last digit is 8 or0, so f(N) is nonpal. The equation is precisely equality of the high-to-low output digits of f(N) with the low-to-high padded-to-w+1 digits of 9N. Leading zero padding for 9N is legitimate here: it is matched to an actual trailing zero of f(N), not to a claimed different physical width.

For two consecutive borrow bits x,y, allowed signed coefficients q_i are
A(0,0)={0,+1}, A(0,1)={−1}, A(1,0)={+1}, A(1,1)={0,−1}.
For true E digits e_i low-first and adjacent reflected pairs (lp,hp)→(l,h), the corresponding mask transition is realizable iff A(hp,h) intersects −A(l,lp). This is q_i and q_(d−i) with the required opposite signs. First aligned pair must be (1,1), fixing the endpoint signs. If d is even the innermost E pair must have equal bits (central q=0); if d is odd the middle E digit participates in the final reflected transition. These pairwise independent existence tests are sufficient to choose the whole anti Q (checker reconstructs q_i for each terminal witness).

## Finite exact N-equation graph

Read true N digits H,L from the outside in. State fields are
(l,h,p,q,alpha,beta,np,first),
with low incoming and high outgoing reverse-add carry l,h; low incoming and high outgoing multiplication-by-nine carry p,q; next required high/low Y emissions alpha,beta (one-position offset from growth); flags for any unequal reflected N pair and first pair.

Roots use l=0,h=1,p=0,q∈{0,8},alpha=1,beta=q, first=1,np=0. Require first H∈{1,9},L=9; then all digits belong to {0,1,8,9}, because 99E=(10²−1)E normalizes signed differences of binary digits and one-bit borrows. Each pair must satisfy
9L+p=alpha+10p′,
H+L+l=beta+10l′,
H+L+h′=alpha′+10h,
9H+q′=beta′+10q
with addition carries bits and multiplication carries 0..8. The first and last equations implement 9N in opposite column order; the middle two read literal reverse-add. Growth alignment is encoded by using the required emissions alpha and beta at adjacent pairs. Update to the primed values.

At a true even N center, l=h,p=q,alpha=beta seal both walks, including growth's extra middle digit. At a true odd center c, require 9c+p=alpha+10q and 2c+l=beta+10h. These are exact, not virtual-center relaxations. Every actual equation solution induces a path; conversely concatenated digit walks with these seals normalize the original integers.

## Exact binary E and anti-mask product filter

Add forward/backward ×99 multiplication carries u,v, initially0. For the same N pair read E bits x,y (padded to width w),
99x+u=L+10u′,
99y+v′=H+10v.
Carry range 0..98 is a valid over-inclusive bound (the local equations enforce true carries). High E must have exactly σ initial zero bits, then a one, then arbitrary binary bits. Low E begins1 automatically from N units9. At even N center require u=v. At odd N center choose binary ec with 99ec+u=c+10v.

Because true E width is w−σ, its high padded bit stream is delayed σ positions relative to its low stream. Buffer the unmatched low E bits in a queue of length≤σ; once the high padding is passed, align each new true high bit to the oldest low bit. Store the previous aligned E pair and a nonpal E flag, and apply the exact anti-mask transition above on each new aligned pair. At N center, the queue (plus any central E bit) contains precisely the remaining central true E bits; process these from both ends with the final mask center condition. This is a finite-state delayed alignment, not a bounded length sample.

The checker computes the complete reachable state set independently for σ=1,2, without a horizon or resource cap, with both nonpal flags retained. It enumerates every terminal gate, reconstructs one literal witness per gate, verifies N=99E, exact widths and equation, safe intermediate f(N), and reconstructs actual anti signed q coefficients. Counts:
- σ1: 112 reachable states, 200 arcs, 6 terminal gates, 0 nonpal E. Representative N are palindromes (invalid as safe-source bridges).
- σ2: 310 reachable states, 524 arcs, 10 terminal gates, 0 nonpal E. Representative E are palindromic masks 11,111,110011,1100011, etc.

The zero nonpal-E terminal count is exhaustive under the stated binary anti-mask and true-width constraints because both flags are part of the finite state and all edges/seals are local exact arithmetic equations. It does not exclude arbitrary signed oracle masks with different endpoint conditions or other equations beyond rev(f(N))=9N.
