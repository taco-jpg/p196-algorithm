# Ordered affine renewal of arbitrary periodic stocks

2026-12-31 Pacific. **Conditional all-time construction theorem and independent arithmetic checks; no accepted physical cycle or Lean-checked existence theorem.** Original decimal reverse-and-add and original Lean 4.19 definitions unchanged. Read the original [transducer](../../../lean/P196/FoldedCarryTransducer/Definitions.lean) and [folded-language soundness theorem](../../../lean/P196/Foundations/LychrelDigitSums.lean). Starting checkpoint: [terminal scalar front](../constructive-interface/terminal-scalar-front-20261231.md), commit 2988f90fd609a1841e5451016ae96a8bb506e15d.

## Exact arbitrary-motif physical insertion

A folded row consists of ordinary pair sums q in 0..18, q[0]>0, and absent center or actual doubled center c in {0,2,...,18}. Its full raw symmetric coefficient word is q ++ [c if present] ++ reverse(q). Normalize from the low end with carry zero; append the actual final carry if one. Refold the actual digits. This is the original nextWidth and nextColumns on the admissible finite prefix, including the true odd center and overflow cases. Realizability follows by choosing leading-side digits min(9,q[i]), trailing-side digits q[i]-min(9,q[i]), and center digit c/2.

A marker is a region [a,b) with three complete copies plus a possible partial copy of primitive motif M of length p. Its padding x is a nonnegative multiple of p, representing x/p additional copies. All markers are disjoint and ordered. At cuts i=a+p and j=a+2p the original transducer states agree: low carry, reverse high carry, overflow flag, pending high digit in overflow, and started=true. Indeed the bit carry update z -> floor((v+z)/10) is constant for v!=9 and identity for v=9. A whole motif therefore induces either a constant or identity map. With complete copies on either side of these cuts, both directional carries agree. The pending high digit comes from equal preceding coefficients and equal reverse high carries. Both cuts are internal. Duplicating the block is therefore an exact original transducer loop, not an imposed interior clock.

Its image is an equal-length block in the true next folded row at the same pair index before earlier insertions. Both actual terminal carry and center are unchanged. Any number of disjoint loops can be inserted independently; shifts of later cuts preserve their states. If the image has primitive period p' dividing p, its added cells count as copies of the shorter motif. Images in a contiguous periodic region with the same primitive period and phase may merge. Newly detected periodic regions in unmarked material may be promoted. This allows multiple periods, changing periods, stock births/mergers, arbitrary actual overflow calendar, and changing exterior and center collars.

## Exact affine transfer

First compute the actual unpadded next row. In each target periodic region j of primitive period p'_j and real base length ell_j, retain b_j=3 p'_j+(ell_j mod p'_j) cells. Set signed delta_j=ell_j-b_j. Normalization may increase the base length; that transition is applicable only if its resource pays the debt. Each old variable i is sent to exactly one target f(i) in physical order, so f is nondecreasing and p'_{f(i)} divides p_i. No added cells are duplicated or discarded:

    x'_j = delta_j + sum_{i:f(i)=j} x_i.

The expanded rows agree with the true physical step whenever x'_j>=0 for all j. Divisibility follows from the period relation and offsets. A new stock has no source ancestor; a merger has several. The center is part of the normalized state, never an independent fake clock. The exact BadWord predicate is preserved by padding: only the coefficient alphabet present, outer coefficient and actual center matter. Consequently a nonbad admissible base stays nonbad under any allowed padding.

## Exact infinite feasibility theorem for a specified finite normalized cycle

Suppose T physical edges return to the identical base row, marker intervals and periods, and true center. At phase t compose the transfers as

    x_(t,j) = d_(t,j) + sum_{i:f_t(i)=j} x_i.

At the end f=f_T is a nondecreasing self-map of the ordered root marker set, and d=d_T. The following three tests are necessary AND sufficient for an infinite nonnegative, correctly divisible padding orbit of this specific cycle:

1. For every nonfixed marker i, compute its forced steady value z_i=d_i+sum_{k:f(k)=i} z_k in predecessor order. Require z_i>=0.
2. For every fixed marker a=f(a), require beta_a=d_a+sum_{i!=a:f(i)=a} z_i>=0.
3. At every phase t, every counter j with no fixed-marker ancestor under f_t must satisfy d_(t,j)+sum_{i:f_t(i)=j} z_i>=0.

Proof. A nondecreasing map of a finite linear order has no directed cycles of length >1: if f(i)>i, successive iterates are nondecreasing; if f(i)<i, they are nonincreasing. Deleting fixed self-loops gives an acyclic graph feeding the fixed markers. After finitely many laps, in ANY padding orbit the nonfixed counters are forced to z_i, independently of their initial values. Negative z_i is impossible. Each fixed counter then changes by exactly beta_a per lap, so negative beta_a is impossible. All phase counters lacking a fixed-marker ancestor are now forced, proving necessity of test 3.

Conversely set nonfixed root counters to z_i. These satisfy their period divisibility by induction in predecessor order. Set fixed counters initially to zero and increase them to sufficiently large nonnegative multiples of their periods. Every other phase inequality contains at least one fixed counter with coefficient one, so increasing such a counter pays its entire debt and cannot invalidate other inequalities. The macro leaves every nonfixed counter unchanged and increases each fixed counter by beta_a>=0. The root is thus componentwise nondecreasing after each lap. All phase maps have nonnegative linear part, so every intermediate inequality stays valid forever; divisibility is preserved by the physical period relation. Exact physical insertion and the original BadWord exclusion give a nonempty closed admissible folded language. Its original symbolic-language soundness theorem gives DecimalLychrelExistence IF a concrete cycle passes the tests. The witness is the next actual integer of the initial realization, avoiding an assumption that that realization itself is nonpalindromic.

This is a complete decision for the infinite resource-feasibility problem of a specified normalized cycle. It is not a decision for all Lychrel numbers and is not an existence proof without a cycle.

Synthetic example (not physical): f=(1,1), d=(2,-1), intermediate f_1=(0,1), d_1=(-2,-3). Root (2,3) grows to (2,4). The method can pass despite negative raw offsets. Conversely f=(0,1),d=(-1,2) has positive total gain but an impossible depleting anchor. Replacing the first intermediate debt above by -3 makes an anchor-free phase impossible even if the final gain is positive.

### Conservation and a single-anchor construction target

Let G be the actual number of overflows per cycle. Equal center parity makes G even. Folded width increases by G/2, every source extra cell has one destination, and base width returns. Thus sum(d)=G/2. At the forced steady transient vector, sum(beta_a)=G/2. In particular if every root marker lineage flows to ONE fixed anchor, its drift is automatically G/2. Only the nonfixed values and anchor-free phase constraints remain. Its primitive period p must divide G/2; more generally positive gain is a sum of nonnegative multiples of the fixed-anchor periods. A feasible physical cycle must have G>0, because positive reverse-and-add integers strictly increase and cannot stay forever in a bounded width.

## Actual verification and search results

- Homogeneous affine edges: 28,375 direct decimal steps and next-palindrome tests, 3,046 merges, 452 births, 170,766 negative offsets.
- General motifs: 2,500 direct integer checks, 7,720 exact cut-state equalities, 408 period reductions, 6,010 negative offsets. Another 1,000 checks with optional new periodic births enabled: 3,079 loop equalities, 155 reductions, 2,428 negative offsets. A previously unmarked period-four region of eight copies normalized to three copies with exactly 20 extra cells and exact expansion readback.
- Independent synthetic integer programs: all 1,000 matched the ordered flow algorithm (46 feasible, 954 infeasible). These checks are diagnostic, not proof by an external solver.
- All-run quotient: 77,462 starts, 418,705 nonbad symbolic edges, 127 merges, 101,362 births, no repeated normalized state found.
- Selective homogeneous quotient: 3,470 starts, 1,482,423 nonbad symbolic edges, 12 merges, 2,763 births, no repeated state; 2,872 width exits, 507 horizon exits, 90 bad exits, one memo exit.
- Short independently marked periodic motifs: 500 starts, 44,764 edges, 278 period reductions, all width exits, no cycle.
- Two independent P53 alternating island motifs: 36 starts, 10,022 edges, 37 births, all width exits, no cycle.
- Longer P53 quotient with newly arising primitive periods up to 64: six starts, 7,667 edges, eight births, all width exits, no cycle. Longest path 1,713 edges; maximum actual G on one path 663. The initial call timed out before returning output; the exact completed log was read subsequently.

These are normalized symbolic edges, not necessarily long feasible physical trajectories: unpaid debts are explicitly possible. No all-width exhaustion or actual witness is claimed. The deterministic quotient did not produce a complete recurrent state on which to invoke the infinite feasibility decision.

## Reproduction

Four Python sources are byte-identical to their locally executed versions:

| File | Git blob |
|---|---|
| stock_quotient.py | edefd8c4603c105f1986363796756e05f03a222a |
| periodic_stock.py | 71eaaacfd110ae18b2b20f35647e376319cdc3a0 |
| periodic_scout.py | 36dc6dfe4cbaa49a3018ebc3f5e5998bf515a273 |
| flow_check.py | a756142d20f6339074e266ac44cc57e9408ae79f |

    python stock_quotient.py
    python periodic_stock.py
    python flow_check.py
    python periodic_scout.py 0 500 240 200 20
    python periodic_scout.py 1 36 600 2200 32
    python periodic_scout.py 1 6 2200 4500 32 64

C++ scouts and exact logs are additionally preserved in the local downloadable archive. ConeRenewalDraft.lean is SOURCE ONLY, UNCOMPILED: a conditional bridge to the original folded-language theorem. Neither lean nor lake was available. Serotine registration was rejected at AGENT_LIMIT; no other agent was stopped or impersonated. No Lean verification claim is made.

Next: synthesize a single-anchor physical macro with finite auxiliary stocks genuinely consumed and recreated, allowing explicit finite-stock retirement and zero-width insertion. The current deterministic quotient retains every existing free marker, so it does not yet explore those contact rules. Its exact ordered resource solver can consume such a macro once physical edges are established. Target January 4, deadline January 5, 2027. Decimal Lychrel existence remains unresolved.
