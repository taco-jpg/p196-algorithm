# Forced eight-clock exterior and unrestricted periodic-stock transfer

2027-01-01. Intake main 245a0c12ac284e842bd59fbc8483794d942c5fe8; later main 00e8efc2505ff594b3c85216a1c903c4e3207d33. Reviewed original Lychrel196 definitions, lean/lean-toolchain (4.19.0), current research state, terminal-scalar-front at 2988f90fd609a1841e5451016ae96a8bb506e15d, and moving-center-safety. No accepted existence proof. Paper proof and executed arithmetic only, not Lean verified.

## Forced exterior period

For k folded pair sums q, run low carry from 0 and high carry from the actual inner boundary bit. Let l_i,v_i be low and high emitted digits indexed outside-in; final high carry g is the growth flag. F next prefix is l_i+v_i. G next prefix is l_i+v_(i-1), v_(-1)=1. This holds when width >=2k; every positive orbit eventually reaches such width by strict numerical increase.

Full enumeration of 6498 three-pair states and the four independent FG cut-bit choices gives a finite overapproximation of every actual alternating orbit. Deleting vertices without incoming or outgoing edges leaves precisely the directed cycle
(8,12,9) -> (8,13,5) -> (8,14,8) -> (8,16,16) -> (8,12,9).
The G-phase prefixes are respectively (17,5,0), (17,6,11), (17,8,17), (17,13,14).
Every infinite path eventually lies in the recurrent core. F emits outer digits 8 and 9; G emits outer digits 7 and 1. Consequently ANY positive orbit with eventual strict FG has a palindrome-free suffix (choose a sufficiently late iterate as witness). A stationary head in any eventual strict-FG orbit whose first three pairs return has temporal period divisible by eight. The physical center does not enter this safety criterion; its actual carry still must be respected in any construction. This is conditional, not existence.

## Complete periodic stock classes

For T=4p, width gains p folded pairs. Every tile with spatial period dividing p is represented by length p. Enumerate all cyclic coefficient words, modulo rotation, and all consistent cyclic carry histories (including ambiguous all-nine rows). Keep exact oriented temporal returns after T. Store their full interface histories (incoming low carry, outgoing high carry, previous high emitted digit on G), including every spatial rotation. For any stationary head attached to such a tile, a spatial path must join the real exterior (low=0, high=g, previous high digit=1 on G) to one such target. Enumerate the entire reachable finite interface graph with q_T=q_0 at every head column; the first coefficient 8 at F follows from the forced period theorem. Reachability is over arbitrary head width, not a width cap.

| p | clocks | tile orbits | cyclic traces | targets | head nodes | edges | result |
|---:|---:|---:|---:|---:|---:|---:|---|
|2|8|5|260|260|244769|263568|EXHAUSTED|
|3|12|77|4172|4304|577|576|EXHAUSTED|
|4|16|19|65554|65596|2000053|2000052|CAP (1461112 processed)|

No target found. Eight- and twelve-clock same-phase periodic-stock renewals of this class are excluded at arbitrary stationary head widths. Twelve also violates the forced eight-clock exterior period. Sixteen remains unresolved, not excluded. At p=3 there were 66 nonuniform tiles; at p=4 there were 14. This searches arbitrary cyclic stocks rather than only (0,9,9). The results do not exclude moving heads, longer time multiples, other calendars or general Lychrel numbers.

## Checks and next target

20,000 independent ordinary-integer comparisons (9051 F,10949 G) checked carry prefix formulas, canonical length and actual center. The full three-pair graph independently reproduced the directed four-cycle and eight cut-bit traces. An initial assertion wrongly expected four self-loops; corrected and reran. Lifted prefix diagnostics are not all-width exclusions. Lean and Lake returned 127. Serotine join was refused AGENT_LIMIT; no agents were stopped.

Next construction: match a head of period 24 (or a larger multiple of eight) to the prior 12-clock moving-center collar and its periodic stock. Six new folded pairs per 24 clocks are compatible with the three-cell tile. Eventual FG alone suffices for infinite palindrome exclusion, but no actual indefinitely alternating finite seed or all-time physical closure was established.
