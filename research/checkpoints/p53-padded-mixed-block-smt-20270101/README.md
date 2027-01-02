# P53 padded mixed-block synthesis (2027-01-01)

OPEN; exact conditional paper reduction and external SMT computations, not Lean verification. Main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 and recent head commit e0774f7347e9a91e6b04f56a5fadf89e7ba0963a do not establish existence. Required free-calendar-periodic-quotient-20261231 README blob 6a3479530600c012fd178632b52cd794058515f7 and prior P53 autonomous cap checkpoint were read. The project toolchain is pinned at Lean 4.19.0.

## Exact padded-cap synthesis

Use the autonomous P53 head H_t from the preceding checkpoint with period 12, p=(1,0,1,0,0,1,0,1,0,1,1,0), g=(0,0,1,0,0,0,1,0,0,0,1,0). Choose T divisible by 24, parity E_{t+1}=E_t xor g_t and width L_t=2m+E_t. A row C_t is symmetric in [0,18], with even center at odd width. Require normalization from p_t to 1-p_t, with d_i and carries in their ordinary decimal ranges. Append digit 9p_t on growth, form symmetric B from the digit sums, and remove exactly s_t=g_t E_t outer pairs (if s_t=1 they must equal 9). Require the remaining row to equal C_{t+1}, including last-to-first. All time rows are independently chosen; no 24-period constraint is imposed at T>24.

These equations permit arbitrary leading 9 pairs; the opposite port prevents an all-nine row. They are not a fixed canonical width restriction. For a canonical cap orbit whose half width is bounded by m, insert matching leading/trailing 9s to bring each phase to L_t. Such inserted 9s preserve the actual opposing carries. On growth the appended high stock digit is exactly 9p_t. Normalizing the padded cap gives the padded target, with exactly s_t pairs removed to restore L_{t+1}; for s_t=1 the removed pair must be 9 since the canonical target fits. Thus any bounded periodic canonical cap of the chosen period and width bound has this representation. No assumption about the positions of canonical cuts is needed.

The full physical row H_t 9^k C_t 9^k rev(H_t) has next reserve k'=k+|H_t|-|H_{t+1}|+s_t. Starting with k=2 gives k_t>=2 because |H_t|<=53. At least one mirrored stock digit differs on every step, including growth (use the second low stock digit). The lap reserve increase is 3T/24, positive. A satisfying assignment would give a positive ordinary decimal Lychrel seed by normalization, with all-time safety by induction. This is a conditional paper argument; there is no satisfying assignment in this run.

Use exact unsigned five-bit quantities for q,d,c. Every carry equation side is <=19; digit sums <=18, so bit-vector arithmetic has no wraparound. A SAT candidate is independently checked by expanding ordinary decimal rows, carrying and comparing against integer reverse-and-add.

## Executed bounded synthesis

Python ctypes using the system libz3.so.4, no Python z3 package required. Initial smoke cases (T,m,parity): (24,1,0), (24,4,1), (48,1,0), (48,4,0) returned unsat; (48,8,0), (72,4,1) timed out at 1200 ms. Main grid: T=48,72,96,120; m=2,3,5,6,8,12,16; both parity values, 4000ms each, eight workers. 56 instances: 15 UNSAT, 41 UNKNOWN (timeout), 0 SAT. UNSAT cases:
- T48: m2,3 both parities.
- T72: m2,3 both parities.
- T96: m2,3 both parities.
- T120: m2 both; m3 parity0.
No solver proof object or Lean proof was checked. These are external solver outcomes, not a verified exclusion. In particular larger widths and longer periods remain open; unbounded nonperiodic caps are not covered. The main grid and smoke cases together gave 19 UNSAT, 43 UNKNOWN. No physical candidate existed to replay. Prior head cycle was independently recomputed exactly.

Serotine registration returned AGENT_LIMIT; no agents stopped. Local runtime has no Lean executable. No existence or global impossibility claim.
