# Binary-stock erasure and exact internal scalar debt

2026-12-31 Pacific / 2027-01-01 UTC. Paper proof and executed arithmetic checks, not a Lean-verified existence witness. Original terminal-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d read; main README remains unresolved. Latest retrieved research commit d0c384a524a19522b45249c5908c39fd1d463bca is a quotient carry reduction.

## All-width exact merger and converse

Use folded mirrored digit sums outer-to-inner. Let s belong to {2,4,6,8,10,12,14,16}, d=(s+floor(s/10)) mod 10, 1<=d<=8, s'=2d. Define B_d={d,d+9}. Then s is in B_d. For q_i=d+9 b_i, b_i in {0,1}, both outgoing carry bits equal b_i regardless of incoming bit. Within a binary stock the low emitted digit is u_i=d-b_i+b_(i-1), high digit v_i=d-b_i+b_(i+1). At an actual G clock, the shifted fold gives u_i+v_(i-1)=2d for EVERY adjacent binary pair, so arbitrary mixed words collapse into homogeneous stock.

Conversely read backward from the homogeneous stock. At the cut the next low emitted digit is u=d-b+l, with b the incoming high bit and l the outgoing low bit of the preceding coefficient a. Matching the new scalar requires v=d+b-l, hence a mod 10=d-l. The two possibilities d-l and d-l+10 are distinguished uniquely by low outgoing bit l, since 0<=d-l<=8 and incoming bit x is at most 1. Thus a=d+9l, its outgoing high bit is l and its emitted low digit d-l+x. This is the same state shape. No other coefficient can match, at any width. The complete backward matching suffix is exactly B_d*.

For normalized exterior p ending in a symbol !=s, write H=|p| and m=the length of its maximal B_d suffix. Under G the preliminary head of length H+1 trims exactly m scalar symbols, so H'=H+1-m. If the whole head is binary, actual overflow forces its first bit 1 and first new coefficient d, not 2d, giving the same formula; empty head at G also gives first coefficient d. Under F the previous terminal-scalar argument gives H'=H or H+1. This is an exact arbitrary-retreat law, not merely the earlier one-letter exceptional G condition.

Explicit physical family: for ANY word B in B_d^m, m>=1, reserve k>=4, and normalized inner cap q with actual optional even raw center c, source [10]++B++s^k++q forces true G. First two output coefficients are 1,d+1 (the low incoming to B is 1, the guard's emitted high digit b cancels the first binary bit). If q',c' are the normalized updated cap, its successor is exactly [1,d+1]++(2d)^(k+m-1+e+|q|-|q'|)++q', where e=1 iff the source has an odd actual width. Thus at fixed m all 2^m distinct folded inputs share one folded successor, not necessarily one ordinary integer successor. Every input contains 10 and an s distinct from 0,11, excluding both original next-palindrome patterns. No later safety follows from the single merger.

## Nondepleting internal-stock construction criterion

For stock reserve >=4, let normalized exterior p and inner cap q evolve separately. Head: low carry enters p at 0; high carry enters p at r=floor(s/10). Its true high exit determines g. Fold aligned digits on F or shifted high digits on G; append seam (s+l)%10+d on F or (s+l)%10+last high digit on G, using 1 when head is empty on G; trim trailing 2d. Cap: reflect q around its actual optional even raw center, add one sentinel s at each end, enter with r, compute emitted digits (sentinels reset outgoing bits to r). On G append emitted scalar digit d and fold with the new true center; on F fold without appending. Trim leading 2d. Separation of both cuts is guaranteed by reserve >=4.

Iterate s'=2d along (6,12) or (2,4,8,16,14,10). Let G(t) count overflows, M(t) sum maximal binary suffix lengths at G, E(t) count F clocks advancing the head, C(t) be cap width, e0 the starting odd-width indicator. Then

    k(t) = k0 + floor((G(t)+e0)/2) - G(t) + M(t) - E(t) + C(0)-C(t).

Proof: total folded width gains exactly floor((G+e0)/2); head gain equals G-M+E; subtract cap width change. If the autonomous head and true-center cap have uniformly bounded-above debt D=G-floor((G+e0)/2)+E-M+C(t)-C(0), choose a finite k0>=4+sup D. If every phase also has a coefficient >9, both original next-palindrome patterns are excluded since s is never 0 or 11. A finite canonical decimal realization (or its first successor to ensure time-zero safety) then gives actual existence by induction. Conversely any permanently separated scalar stock in this architecture has bounded debt. No fixed temporal or spatial period required. The needed trajectory remains missing.

On F within a binary interior, q'_i=2d+b_(i-1)+b_(i+1)-2b_i. On a cyclic binary block, requiring the output immediately in the next binary alphabet forces q'_i=2d, because the difference is at most 2 rather than 9. The resulting discrete Laplacian equation forces constant b by the maximum principle. Therefore direct one-F regeneration of a nonconstant cyclic binary texture is impossible; multi-clock regeneration or distinct interfaces are needed.

## Executed checks

- 42,493 direct integer head-stock-cap decompositions, true centers, parity, exact G retreat and F advance; additional exhaustive 51,984 canonical head transitions at widths 0..3.
- 20,080 ordinary integer binary merger checks, including all binary words of lengths 1..8 for all eight phases and longer randomly generated words.
- Eight reachable retreat automata each have four states and eight edges; pumps tested through exponent 50. Algebra establishes arbitrary exponent.
- Autonomous head scout: 17,996 starts, 1,968,964 traversed edges, 1,721 observed retreat events, max observed retreat 5, no cycle. Truncation and memoization make this a scout, not a global exclusion.
- Exact all-period bounded-head graph: phase s, unknown high input bits for each prefix, prune vertices with no predecessor or successor. Extend surviving prefixes and repeat. At width K use actual high input r and require seam 2d (so the next normalized head still has width <=K). Deterministic functional cycle detection, no temporal-period bound. Every padded bounded head cycle survives the prefix pruning. For (6,12), depth5: 1,823,240 candidates, 994,942 core states, 279,466 exact edges, zero cycles. Depth6 would require 18,903,898 candidates. For (2,4,8,16,14,10), depth4: 478,116 candidates, 287,880 core, 81,212 exact edges, zero cycles. Depth5 would require 5,469,720 candidates. Both exceed the 3,000,000 cap. Excludes eventual head width <=5 and <=4 respectively within separated-stock architecture, not wider or unbounded heads.

Serotine returned AGENT_LIMIT; no agents stopped. Lean executable not installed; no kernel check, no existence claim. Next objective: construct multi-clock binary-resource regeneration satisfying bounded D rather than fixed-horizon simulation.
