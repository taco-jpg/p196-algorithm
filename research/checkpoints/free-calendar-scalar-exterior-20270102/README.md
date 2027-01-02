# Free-calendar physical scalar-center synthesis (2027-01-02)

OPEN; no witness, not Lean-verified. Current main README and recent commits checked first (latest observed ea757da6848d2d407021fab68a998a0dca089b27). Required free-calendar-periodic-quotient-20261231/README.md, prior P53 opposite-to-equal scalar, autonomous cap, nested free-port core, and sheared-stock checkpoints read.

## Distinct constructive architecture

Remove P53 and its imposed growth calendar entirely. Seek a fixed-width periodic exterior H_t and an arbitrary finite scalar reserve m>=2, with symmetric coefficient row H_t q_t^m rev(H_t), q_t even in [0,18]. The scalar dynamics are b_t=[q_t>=10], s_t=q_t-9b_t, q_(t+1)=2s_t. The scalar emits s_t in every column, preserving carry b_t. Its odd center is always genuinely even.

For an arbitrary binary growth necklace G of positive weight, construct the temporal spatial graph. At each phase the outer root is (l,h,z)=(0,g,1) if g=1, (0,0,-1) otherwise. At an inward column with coefficient x, let u,A=divmod(x+l,10), choose v binary and require B=x+v-10h in [0,9]. The emitted high mirror digit is C=B on flat and C=z on growth. The next phase coefficient is A+C; next spatial port is (u,v,-1) or (u,v,B). Require cyclic temporal coefficients across the entire T-clock block. First spatial column must have positive coefficient at every phase. This is necessary for a cyclic family whose rows are actual sums of canonical digits and their reverse. Append to graph state a T-bit mask accumulating each phase's observed true digit mismatch A!=C. In particular, safety is not inferred from a projected carry signature.

Terminal ports are (b_t,b_t,-1) on flat or (b_t,b_t,s_t) on growth, for any of the ten even scalar roots that return after T clocks. Require every phase's mismatch bit. The growth terminal z=s is essential: the last high exterior emission, shifted inward by the true leading carry, must equal the scalar digit. Then for every m>=2, the complete normalized digit word in units-first order consists of the low exterior emissions, m+g identical scalar emissions, and the reflected high exterior emissions (including the leading 1 when g=1, with its boundary digit absorbed into the scalar on growth). More precisely, compare the first w low digits with the first w digits of the high word in reverse order, including the added leading carry when g=1; what remains between these two w-digit ends consists of m+g copies of s. Consequently the next symmetric coefficient row is exactly H_(t+1) q_(t+1)^(m+g) rev(H_(t+1)). A mismatching compared pair gives an ordinary nonpalindrome, independently of m and parity.

A path to such a terminal therefore gives a positive finite ordinary seed by normalizing the first coefficient row. Induct on all clocks with m'=m+g, and after each lap reserve increases by sum(g)>0. No finite simulation extrapolation is needed for this sufficient criterion. No compatible path was found.

## Executed synthesis

Run node search.js 16 20000 (only T<=16 supported by the packed mismatch mask), and node controls.js. Search includes all nonzero binary calendar necklaces of lengths 1..16, including nonprimitive necklaces, removing rotations only. Exact temporal paths are enumerated by backward coefficient reachability and forward enumeration. Every completed graph exhausts arbitrary fixed exterior widths in this architecture. The cap is 20,000 distinct augmented states per calendar. Nine calendar graphs truncated.

T calendars states edges processed truncated
1 1 0 0 1 0
2 2 8 8 10 0
3 3 5 5 8 0
4 5 45 45 50 0
5 7 26 26 33 0
6 13 45 45 58 0
7 19 178 178 197 0
8 35 20403 20403 18252 1
9 59 3023 3023 3082 0
10 107 676 676 783 0
11 187 38340 38357 37544 1
12 351 30151 30151 28213 1
13 631 3520 3520 4151 0
14 1181 39908 39908 38350 1
15 2191 25637 25637 25637 1
16 4115 103521 103521 76040 4

Totals: 8907 calendar necklaces, 265486 discovered states, 265503 generated edges, 232409 processed states (includes initial roots), 9 truncated, zero witnesses. Independent controls: 30000 admitted complete physical checks out of 113868 random trials, verifying exact ordinary BigInt arithmetic, true growth, coefficient rows and palindrome/mismatch equivalence. No discrepancy. Controls are one-clock checks, not independent graph or Lean verification.

No local Lean executable. Serotine authenticated status disclosed no available slot; no registration or interruption. No unconditional existence or global impossibility claim. A further constructive generalization would use a nonconstant center tile with phase-permuting alignment, replacing the scalar target by a renewable physical center language. This remains unresolved.
