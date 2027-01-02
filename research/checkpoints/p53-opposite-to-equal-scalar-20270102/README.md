# P53 opposite-port stock to equal-port scalar center (2027-01-02 UTC)

OPEN; no Lychrel witness. Exact paper reduction and computational exclusions, not Lean-verified. Current main README and recent commits (latest observed 4e255b30dd6ad663962c8ce7040d24594c448bbc), required free-calendar-periodic-quotient README blob 6a3479530600c012fd178632b52cd794058515f7, equal-port-scalar-bulk and nested-free-port-core and sheared-stock-connector were read.

## Distinct renewal construction

Rather than synthesize another opposite-port center, take a genuine equal-port even scalar center, with a possibly nonperiodic connector. Use the independently regenerated P53 head H_t, its original outgoing carry p_t and growth g_t. A symmetric coefficient row (units first) is

    H 9^k A q^m rev(A) 9^k rev(H)

with q even in [0,18], k>=2, m>=2. Let b=[q>=10], s=q-9b, Q=2s. The middle scalar forces carry b and emits s at every digit regardless of parity. Require norm(A,p)=(D,b) and norm(rev(A),b)=(E,1-p). These are actual normalization guards, not arbitrary port guesses. The low outer nine stock emits 9(1-p), the reversed high stock emits 9p. P53 H' is obtained as in the predecessor construction (normalization, actual growth and trim). At a flat clock form Z=D+rev(E) pointwise. At a growth clock form Z=(D followed by s)+(9p followed by rev(E)). Strip l leading 9s and r trailing Qs, leaving A'. Then the exact next row has the same shape and

    k'=k+|H|-|H'|+l,
    m'=m-g+2r.

Indeed, on growth the high digits shift one place right against the low digits, the outer stock provides the first high digit of Z and the scalar provides the final low digit. The extra connector cell consumes one scalar cell after both copies of the connector are placed. Trimming changes reserves by l and 2r respectively. On flat there is no shift. The scalar center of odd length is even, so every row has the true center, and normalization of a row yields a positive ordinary integer whose next ordinary iterate is the normalization of the next row. The outer nine stock has opposing emitted digits, guaranteeing a mirror mismatch on either growth or flat clocks if at least two stock pairs remain.

Thus an infinite guard-admissible A trajectory suffices if sum(g-2r) has bounded upper partial sums; k is independently nondepleting over complete exterior laps. For a T-clock returning A,q cycle, summing |A'|-|A|=g-l-r yields sum(l+r)=sum(g). Put d=sum(l). The gains are d and sum(g)-2d, so both nonnegative iff 0<=d<=sum(g)/2=T/8, and the combined physical width strictly grows. Finite initial reserves chosen above the largest prefix deficits give an induction in ordinary decimal arithmetic, with no padded leading zero. No such trajectory was found.

## Executed trajectory search

Run node scout.js. 2,218,558 canonical roots (all widths 1..3 at all 12 phases for all ten even q, also width 4 at phase zero; deterministic sampled larger roots); 735,286 admitted clocks, 2,218,461 guard failures, 97 empty connectors, zero cutoffs, zero cycles. Maximum six clocks. 24,000 complete expanded physical controls independently passed using ordinary BigInt reverse-and-add and actual palindrome tests. The code treats empty connectors as termination and is not exhaustive over arbitrary initial widths.

## All-width periodic sheared search

Run node sheared-equal.js. Reuse the exact local column relation of the earlier sheared-stock connector but now seek the ten scalar temporal target states, rather than other opposing stocks. For a fixed calendar, the inward cut state is (l,h,z), with z=-1 on flat clocks and the previous high digit on growth clocks. For source coefficient x, u,A=divmod(x+l,10), B=x+v-10h for v in {0,1}, 0<=B<=9; next coefficient is A+B on flat, A+z on growth; next port is (u,v,-1 or B). A T-periodic moving seam with d>=0 transport per lap satisfies q_T(i)=q_0(i-d). Store the last d phase-zero coefficients as a FIFO, initially all 9 at the outer stock. At each spatial column enforce the temporal relation against the oldest queued coefficient (or cyclic q_T=q_0 at d=0). Advance the FIFO by the current phase-zero coefficient. Target is equal carry b_t on both sides with z=s_t at growth, plus FIFO entries all q_0; scalar dynamics q_{t+1}=2(q_t-9b_t), q_T=q_0. A finite bridge between exact stock schedules must traverse this graph from the opposing root to one of these targets. No width restriction is imposed on the graph closure. A truly compatible physical construction would additionally satisfy all original physical boundary conditions; graph reachability alone would not prove existence.

All seven closures completed, no target reachable:
    
    T d states edges
    12 0 9 9
    12 1 149 149
    24 0 65 65
    24 1 1213 1213
    24 2 11991 11991
    24 3 250121 250121
    48 1 77821 77821

The T=24 results cover every integer nondepleting lap transport for that calendar and arbitrary finite connector width. Other temporal periods, nonuniform stock changes, nonperiodic connector renewal, and other exteriors remain open. These are finite graph computations, not kernel proofs. Lean executable unavailable in runtime. Serotine authenticated status did not disclose a slot; no registration attempted or other agents stopped.
