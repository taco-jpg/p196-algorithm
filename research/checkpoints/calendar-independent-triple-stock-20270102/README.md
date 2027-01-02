# Calendar-independent triple stock and alternating-growth obstruction (2027-01-02)

Intake main 605ca286f63c7883a48ca3f6beabaae0bd0007cc; main README explicitly unresolved. Reviewed issue 506, terminal-scalar-front-20261231.md at 2988f90fd609a1841e5451016ae96a8bb506e15d, stock-supported-safety-branching checkpoint, original Lychrel196.reverse10, step, orbit, IsLychrel, DecimalLychrelExistence (lean/P196/Foundations/LychrelDigitSums.lean), lean/lean-toolchain v4.19.0. No definition changes. Serotine authenticated but join returned AGENT_LIMIT 409; no other agents changed. Local lean --version and lake --version each exit 127. Paper/computational results only.

## Calendar-independent mismatch stock

The 54 ordered triples obtained by rotating (a,9,18-a) and (a,18-a,9), 0<=a<=8, form an exactly closed circular stock family under both F (no overflow) and G (overflow). Each triple contains a low coefficient, a nine and a high coefficient. The non-nine coefficients force the unique periodic carry in each direction. The two cut ports are opposite at every rotation. For w=(a,9,18-a), the low output u=(a+1,9,8-a) and high output v=(a+1,0,8-a); F emits (2a+2,9,16-2a), G emits (9,a+10,8-a). For w=(a,18-a,9), the low u=(a+1,8-a,0), high v=(a+1,8-a,9); F emits (2a+2,16-2a,9), G emits (a+10,9,8-a). Each output is in the same family: the non-nine entries sum to 18, and are distinct. In both cases u differs from v and from the cyclic right shift of v, and rotation preserves these properties. Thus every calendar, even an adaptive one, preserves a mismatch in every intact interior copy. This is an all-time **conditional** safety invariant; physical depletion of the stock is not ruled out.

## Exact true-center renewal

Use exterior-to-center folded order. For a cut with periodic phase w, arbitrary finite center collar B, actual center digit c or None, prepend two guard copies of w. Feed the unique periodic low carry from the left, process the actual center (raw coefficient 2c when present), propagate high carries back outward. For G pair each low output with the preceding high output, including the known periodic high digit before the guards; for F pair with the same-index high output. On G with absent center, the old innermost high emitted digit becomes the new center; with present center, the sum of the old middle emitted digit and innermost high emitted digit is an extra folded pair, and the center disappears. On F, retain parity and the true emitted middle digit. The first complete guard has exact circular output w' because the second contains a non-nine in each direction. Strip the maximal prefix of the resulting collar word agreeing with the periodic w', rotate the phase by the stripped length j, and record stock drift j-6 pairs. For any sufficiently long physical stock this identity is independent of the head and exact at the true center.

The following two 4-clock cycles replenish one folded pair each. Notation (phase; collar; actual center), dash absent:

(0,18,9; empty; 1) --G,0--> (10,9,8;12;-) --F,0--> (0,9,18;5;-) --G,0--> (9,10,8;14;5) --F,+1--> (0,18,9;empty;1).

(18,9,0;13;-) --G,0--> (9,8,10;4;4) --F,+1--> (18,0,9;empty;8) --G,0--> (8,9,10;6;-) --F,0--> (18,9,0;13;-).

At the fixed exterior cut, the circular bulk under alternating G,F returns after 12 clocks (all six rotations of (0,18,9),(0,9,18) have primitive period 12). The center consumes no net stock, gains three pairs in 12 clocks, and has bounded true collar. A compatible returning exterior would yield the required finite witness by induction, because arbitrary interior reserve is preserved and mismatch is present at every clock.

## Exact obstruction, all exterior widths, all T=12*(odd)

A direct temporal-column reachability calculation for T=12 starts at low-in bits all zero, outgoing high bits equal to the growth calendar, previous high digits 1 on growth clocks. At a column, pick q0 in 0..18 (positive at first column), and for each t pick high-in bit h_t consistent with prescribed outgoing high bit. Compute low carry and u_t from q_t+low_t and high carry and v_t from q_t+h_t. Set q_{t+1}=u_t+v_t on F, u_t+previous_high_t on G. Require q_T=q0 and pass the low-out/high-in traces plus high digits on G to the next column. This enumerates exactly all local stationary-cap solutions without a spatial width bound. Complete reachable graph: 641 states, 640 edges, depth at most two; none of six bulk interfaces reachable.

Independent stronger argument: retain only the first three folded pairs, with arbitrary incoming high bit at their inner edge on each clock. Build the exact finite GF macro graph on 18*19^2=6498 vertices. It has 6155 edges; its unique cyclic strongly connected component consists of the directed cycle
(17,5,0) -> (17,6,11) -> (17,8,17) -> (17,13,14) -> (17,5,0).
All infinite alternating-growth physical paths eventually have this prefix cycle (once width >=6). In particular any temporally returning stationary exterior with at least three total folded pairs needs return period divisible by 8 clocks. Together with the primitive bulk period 12, a fully aligned recurrence in this particular center/bulk family requires T divisible by 24, excluding every odd multiple of 12 regardless of exterior width. Even a cap of width 0,1,2 has at least three total folded pairs when stock is present; apply the prefix constraint to the actual expanded folded row. The first four folded pair graph independently has 123462 vertices, 116929 edges, unique cyclic SCC size 39 and period four GF blocks. This is not an exclusion of all alternating-growth paths or all longer caps.

## Executed evidence

- 10800 independent integer reverse-and-add checks: all 54 tiles, both actual growth flags, random decimal digit splits, arbitrary finite true-center collars, 3..15 stock copies. Compared exact suffix, actual center, overflow and nonpalindromicity.
- Complete center graph reachable from empty collars, max collar width 3: 42774 states, 38360 outgoing transitions exceeded the chosen bound. Five recurrent SCCs: three 10-state F-only cycles and two four-state GFGF cycles shown above. No globally robust center found. Larger width-8 exploration stopped at 300001 discovered states; not an exclusion.
- Temporal cap graph at T=12 completed, and independent first-three and first-four prefix graphs completed.
- No global certificate or Lean verification. Next target: T=24 exterior synthesis seeded by the forced 8-clock prefix; or find a center cycle with adaptive nonalternating growth, while retaining the all-calendar mismatch stock.

See reproduce.py for self-contained core reproduction (Python 3 and networkx). The original executed independent scripts and logs are retained separately in the accompanying run archive. No bounded-scan failure is claimed as a global theorem.
