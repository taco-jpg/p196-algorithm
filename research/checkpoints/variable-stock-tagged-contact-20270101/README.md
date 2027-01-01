# Variable-cardinality neutral-stock quotient and tagged contact return

2026-12-31 Pacific / 2027-01-01 UTC. OPEN. Paper proof of a sufficient all-time criterion, exact C++ computations, independent integer controls. Not a Lean-kernel-checked theorem; no decimal Lychrel witness.

Source context: free-calendar-periodic-quotient-20261231, two-stock-transfer-20261231, centered-stock-relay/P53PureDoubleSplit.lean (A3, B3=rev(comp A3), C3=comp A3, D3=rev A3). Original decimal operation and original true-center semantics unchanged.

## Arbitrarily many stocks, exact births and merges

Use folded half q, optional actual even center coefficient c, and raw symmetric row Q=q++[c if present]++reverse(q), with q[0]>0. Normalize in LSD order with actual initial carry zero, appending the true final carry g iff nonzero. Fold the resulting digits D by reflected addition. This maps raw coefficients to raw coefficients; val(Q) is the first ordinary integer image of a realization, and the next row has positional value step(val(Q)). All rows in the construction are realizable; choose mirrored input digits summing to each q and choose the true center digit c/2.

Fix K>=4. Every maximal homogeneous neutral run (symbol v in {0,9,18}) of length at least K becomes a stock, with canonical length K and independent extra x>=0. All other letters are literal. Pick low cut i=run start+2 and high cut j=|Q|+g-i. The cut is strictly before the true center, and in a growth step the intervening high-side coefficient is v, so one can commute the inserted v past it. The actual normalization carries at i and j loop through v: extremes reset to the same carry, 9 transmits. The normalized low and high inserted digits are respectively v-9*C[i], v-9*C[j]. The resulting folded insertion is therefore v'=2*v-9*(C[i]+C[j]) in {0,9,18}. The actual reference output q'[i] equals v' because i and its required neighboring indices lie in the stock. All cuts are disjoint and mirrored after normalization, including true growth; the center is unchanged by paired insertions. The insertion can be slid anywhere within its maximal v' run.

Each source stock maps to exactly one target run. Mark every such run, plus every other neutral run of length >=K. Normalize all marked target lengths to K, retaining literal runs otherwise. If target reference run j has actual unpadded length ell_j, put d_j=ell_j-K. Then the exact edge on extra counts is

  y_j = d_j + sum_{i:f(i)=j} x_i.

New stocks have no predecessors, merges have several. Negative reference offsets are allowed; the edge as a canonical stock edge requires y>=0. This construction allows any finite number of stocks, no fixed collars or fixed temporal calendar, and genuinely varying f. No stocks are inserted into a physical orbit: normalization is a representation change only.

Safety is parameter-uniform whenever the actual reference normalization is nonpalindromic: the original flat criterion has a high coefficient witness, and the original growth criterion has outer coefficient !=11 or a coefficient outside {0,11}. Insertions do not change the outer coefficient, erase a witness, or change overflow. Thus every nonnegative extra count gives a safe integer image.

## Exact self-cover feasibility for total-map macros

For a nonempty closed canonical path, compose its affine maps to get x'=Mx+d, with each column of M containing exactly one 1, indexed by a function f. Seek nonnegative x with x<=Mx+d and every intermediate count nonnegative. This is decidable without enumerating reserves.

The functional graph decomposes into rooted in-trees feeding directed cycles. Peel noncycle nodes from leaves to roots. For each peeled i its maximal possible x_i is a_i=d_i+sum of the maximal predecessor coordinates. If a_i<0, no feasible x exists. Set x_i=a_i, add this to a_{f(i)}, and continue. For a residual directed cycle the inequalities are x_j<=x_prev+a_j. Their sum requires sum a_j>=0; conversely set all but one tight, choosing the common shift sufficiently large for nonnegativity. Distinct cycles are independent. This constructs a nonnegative self-cover if all those conditions hold.

Check every intermediate affine prefix at these maximal transient values and a chosen feasible cycle assignment. Add a common large M to all cyclic input coordinates. Every prefix coordinate with positive coefficient of M can be made nonnegative; every zero-slope coordinate is already maximal because it depends only on transient coordinates. This is an exact feasibility test for the prescribed macro, not just a sufficient heuristic. A feasible macro gives an actual finite seed by repeating the monotone affine edge path; every phase is safe by the previous argument. Strict increase excludes a physical zero-gain return.

## New contact-enabled all-time criterion

When an actual count y_j is negative but K+y_j>0, materialize that short run exactly and reclassify it as literal (do not add or delete actual coefficients). Marked runs with nonnegative counts remain stocks. This gives a partial tag map f: source stocks -> target stocks or death. The actual row arithmetic and center are unchanged. An increment in a source stock whose tag dies is NOT permitted in this contact branch; every other nonnegative increment is preserved and transported by the partial map. This follows from the exact affine edge: the dying run's length is held fixed, surviving run lengths can only increase, and literal collars and run order remain the same. New runs have no inherited increment.

Take a concrete safe nonempty macro from normalized row S with extras x to the identical normalized row S with extras x+d. Require d>=0. Compose all partial tag maps to obtain f, with death absorbing. Require that for every i with d_i>0, the forward f-orbit never hits death. Since f is a partial function on finitely many stocks, testing n+1 transitions for each such i suffices. Let M be its partial one-hot matrix. By induction the extras after lap n are

  x_n = x + sum_{k=0}^{n-1} M^k d.

Indeed every transported increment has live tags throughout the lap, so every short-stock contact remains the same exact physical contact, and surviving variations cannot violate lower guards. All safe reference phases are retained. This is a sufficient all-time certificate for macros with true stock death, birth, coalescence and negative local resource changes; unlike a simple componentwise cycle it does not require all stocks to survive. The construction is a paper proof conditional on finding a passing concrete macro. The C++ scout tests this exact criterion, not merely a repeat of a compressed string.

## Executed searches

Commands (g++ -O3 -std=c++17):
  ./scout 4 0 10000 240
  ./scout 5 0 10000 240
  ./scout 6 0 10000 240
  ./scout 5 1 3000 400
  ./contact 5 1000 800

| run | edges | expanded-row controls | normalized returns |
|---|---:|---:|---:|
| K4 random | 1752381 | 134798 | 0 |
| K5 random | 1987179 | 152859 | 0 |
| K6 random | 2043727 | 157209 | 0 |
| K5 P53 periodic-wall motifs | 678231 | 52171 | 192 |

All 192 P53 normalized returns failed exact end macro feasibility. Inspection of a separate first-1000-trial replay found 24-clock identity-map returns with alternating +6 and -6 stock increments and final -3, for 6,10,14 stocks. The positive total does not cover individual depleting stocks. These are exact canonical cycles with insufficient reserves, NOT actual infinite orbits.

The contact scout uses physical counts and continues after the first depletion, rather than padding a disappearing run. 1000 P53-motif starts, 752700 safe reference edges, 16014 expanded-row controls, 22906 tag deaths, 26032 repeated normalized-state pairs, zero accepted live self-covers, no observed unsafe output in these explored prefixes. The cap width cutoff is 1500 and horizon 800; this is not an exhaustive physical search. A separate 200-start 600-clock trace run took 117556 edges with 2501 controls and 3795 tag deaths. Nineteen sampled transitions from that run were independently checked using Python arbitrary-precision integers: val(Q')=val(Q)+reverse10(val(Q)), and val(Q) nonpalindromic. No mismatch. The source initial P53 motifs with narrow sampled stocks are numerical physical rows; they are not claimed instances of the wider verified birth theorem.

Next constructive target: a tagged macro which traverses contact and returns to a prior canonical skeleton, possibly via a moving cut or a periodic non-homogeneous stock. Existing depleting T24 cycles identify the exact place to search for a regenerative seam, not a completed cycle. Search no longer requires a fixed number of stocks or forbids consumption of stocks that are replenished afresh. Lean 4.19 not installed in this runtime; no checked theorem claimed. Serotine registration refused at the owner agent limit. No agent stopped.
