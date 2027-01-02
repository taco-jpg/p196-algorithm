# Period-three center: variable-calendar bounded-defect obstruction

2027-01-02 Pacific. Paper reduction plus executed exact finite graph certificate. Not Lean-kernel verified, not a Lychrel existence proof.

The earlier center-defect return gives a strict GF recurrence for a background with triple (x,9,18-x), x != 9, up to cyclic rotation. We now remove the prescribed calendar entirely and classify all infinite center evolutions with at most two terminal defective pairs, even for nonperiodic clocks. This is a defect recurrence, not enumeration of exterior caps or a finite-horizon orbit claim.

## Exact state projection
A state (p,c,w) consists of the terminal cyclic background triple p, true raw central coefficient c (absent for even length, otherwise even in 0..18), and minimal replacement suffix w of length k. If k>0 its first coefficient must differ from p[-k mod 3]. Assume at each clock there are at least six consecutive correct background coefficients immediately exterior to this suffix and their low incoming carry is the cyclic one. This latter condition is automatic if there is another complete correct background triple immediately outside the cut. The class of nonconstant triples is closed under both cyclic F and G maps, as verified directly by cyc in audit.py for all 54 triples.

To calculate the next center state take the final k+6 input pairs. With the two cyclic port bits, normalize the low and high streams by divmod(q+carry,10), initializing the high stream from the real center. For even width the inner high bit equals the final low bit. For odd width compute the digit D and high bit by divmod(c+low,10). The output pair at index i is X_i+Y_(i-g), where g is 0 for F or 1 for G. For G with odd source width append D+Y_last, and rotate the reference triple by one to align it with the true new final pair. The new raw center is 2Y_last for even-to-odd G, absent for odd-to-even G, or 2D for odd F. For even F it remains absent.

The first complete triple contains a coefficient <=8 and another >=10. Each is a reset for both possible incoming bits; the inner defect therefore cannot affect the high stream before the nearest such reset. The leftmost output pair is discarded because G uses its exterior predecessor. Outputs in the next two positions agree with cyclic background (also asserted exhaustively). All outputs further outside the cut coincide with their cyclic background wherever the assumed surrounding cyclic strip applies: the center has no carry influence past the reset and the G dependency uses only one predecessor. Thus the minimal new defect relative to that strip is obtained by comparing the exact emitted tail with its reference and stripping matching leading entries. Any physical orbit that keeps this center-relative strip and defect bound projects to this graph, regardless of exterior length, head sequence or temporal period. We allow both F and G freely, so the graph is a relaxation of genuine autonomous-head dynamics, not a claim that every edge is physically realizable from a single cap.

## Exact all-time recurrent graph

For bound K, there are 54*11*19^K canonical states: for each k>=1 there are 18*19^(k-1) minimal replacement strings; including k=0 telescopes to 19^K. Retain every F or G successor whose defect length is <=K. Delete sinks recursively, then compute the strongly connected components of the remaining graph by mutual reachability.

K | vertices | edges | vertices after sink pruning | cyclic SCCs
---|---:|---:|---:|---
1 | 11286 | 7082 | 118 | six 10-cycles, two 4-cycles
2 | 214434 | 135206 | 310 | twelve 10-cycles, two 4-cycles

Every cyclic SCC is a simple directed cycle, including labeled edges. Each 10-cycle has only F edges. The two 4-cycles are exactly the previously known center-return and its coefficient/carry complement:

A = ((9,0,18), absent, (13,))
B = ((8,10,9), 8, (4,))
C = ((18,0,9), 16, ())
D = ((9,10,8), absent, (6,))
A --G--> B --F--> C --G--> D --F--> A.

Complement replaces each raw q by 18-q and each present c by 18-c. The other cycle is ((9,18,0), absent, (5,)) -> ((10,8,9),10,(14,)) -> ((0,18,9),2,()) -> ((9,8,10),absent,(12,)) -> start, with GFGF.

Every infinite path in a finite graph eventually remains in one SCC because its condensation is acyclic. A positive physical reverse-add orbit must have infinitely many growth clocks: the integer increases strictly at every step and cannot remain bounded in width. Therefore it cannot remain in any all-F cycle. The only remaining possibilities are the displayed GF cycles. This proves the conditional all-time result: **a persistent period-three center with defect length <=2 necessarily has an eventually strict GF calendar and eventually the one-pair absorption/regeneration cycle or its complement.** This excludes every genuinely variable calendar (infinitely many violations of eventual GF) in this bounded-defect architecture, not just periodic calendars through a finite horizon. It does not exclude a larger or unbounded defect, a different cyclic stock, or a strict GF orbit.

## Constructive consequences and limitations

Adding one more terminal defect pair cannot rescue the earlier FGFF exterior using this period-three center family, even if the center is allowed arbitrary phase, arbitrary transient, and arbitrary changing schedule. Any variable-calendar renewal using such background has to exceed two defective pairs infinitely often, lose the stipulated cyclic strip, or change its background class. The strict GF branch still needs a genuine global exterior/center match; related subsequent commit 53a14c401721ecd688a8a2dc3dcfaf16896f3743 gives the existing strict-GF head funnel and an independent longer traveling tile. No duplication of that head calculation here.

A separate exploratory forward genealogy of period-five anti-reflection stock under FGFF found 1470 noncollapsing background phases out of 1800 and no recurrent center from zero/one-defect starts staying within four defects (1,677,884 phase states visited). This is a limited exploratory computation, not a theorem about arbitrary period-five centers; do not use it as a general exclusion. Further period-five calendar experiments were interrupted by runtime limit.

audit.py was executed locally for both K=1 and K=2 using exact integer arithmetic. No solver trust or floating-point arithmetic. The reduction and SCC argument are paper-level; the enumeration is an executable certificate, not Lean-kernel checked. Lean/lake absent in the execution environment. Serotine returned AGENT_LIMIT. No Work, Codex, altered original definitions, or infinite inference from finite physical replay. No positive all-time seed established.
