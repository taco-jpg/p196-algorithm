# Centered period-eight body and the direct head-two obstruction

Exact ordinary decimal folded-pair carry/terminal arithmetic. The
period-eight body below is genuinely true-center compatible, but has
no direct fixed-two-pair exterior in its nonconstant adaptive
component. No full physical seed is claimed.

Start the cyclic raw body \(q_i=18b_i\), with the binary pattern
\(\texttt{10101000}\). The exact cyclic low and high carry sequences
determine the two output digits \(L_i,H_i\) at each ordinary pair.
For F the next raw sum is \(L_i+H_i\), for G it is \(L_i+H_{i-1}\).
The first case is no-growth, the second growth (outside the
periodic region, the true head has its separate leading-one rule).

Under calendar GGGFFFF repeated, the ring enters a period-sixteen
macro cycle at epoch 8. Its phase-zero row is
\([9,14,12,14,9,4,6,4]\).
The period is 112 original clocks with 48 G, so a genuine
center advances 24 ordinary pairs. Cyclic carries are unique
at every phase; at each F the body has a raw sum above nine,
and at each G it has a sum outside \(\{0,11\}\).

The true odd-center roots are cut \(j=2,c=12\) and cut \(j=6,c=6\),
with \(c\) twice the center digit, and \(j\) indexed in the displayed
period. At an even center the incoming low/high carries must agree;
at an odd center the output carry must be
\(\lfloor(c+l_j)/10\rfloor=h_j\). At F the new odd center is
\(2((c+l_j)\bmod10)\); at G from even it is twice the previous
high digit; at G from odd the new ordinary pair must be
\((c+l_j)\bmod10+H_{j-1}\), exactly the next periodic symbol,
and the cut advances by one. The checker verifies all 112 steps
and closure, including true center and parity. This gives an
actual physical *body/terminal* language, not yet an exterior head.

The independently generated p6 body (initial \(\texttt{101000}\))
enters macro period four at epoch 5, aligned at epoch8 with row
\([1,16,1,1,16,1]\). Its centered roots are even cuts 0,3 and odd
cuts 1,4 with center sum16. It has 20 all-low phases in the common
112 clocks; combining it with the p8 body would leave a high
witness if there were a valid seam.

## No direct seam between these particular two bodies

The checker evaluates exact physical addition on two complete
periods of each cyclic ray, using the true exterior cyclic carry
ports, and compares every output column against the prescribed
left/right periodic outputs. The seam can stay fixed, or move
right one at a G; G delayed-digit coalescence is allowed, not
merely equality of source ports. A strict column each period
resets incoming carry, so two periods certify the local contact.
For all four relative macro alignments (periods four and sixteen,
modulo common time shift) and both relative complement choices,
there are 16 calendar phases with no possible direct seam.
This excludes only this zero-collar direct mosaic, not finite
or changing interfaces.

## Exact adaptive body controller

Rotate each centered body so the cut is at index zero.
Starting from the two actual p8 centered roots, enumerate both
clock choices with genuine cyclic carries, true terminal update,
and a body nonpalindrome witness for that clock. The reachable
finite graph has 442 states and 882 admissible edges. Its
nonconstant recurrent component has 438 states and 874 internal
edges; 436 states permit both clocks inside it. The only two
danger states are the even-center raw bodies
\([4,9,9,14,14,9,9,4]\) and its complement. Their F collapses
to uniform nine; G stays in the controlled component.
The greatest robust both-clock core is just uniform18
with even/odd center. This does not give a literal infinite
trajectory: an actual exterior is required, and unrestricted
center-persistent extreme stock is separately known to fail.

## Exact direct actual head of two ordinary pairs

For each controlled centered state, each of eight possible
body start alignments, and each actual raw head pair
\(a\in1..18,b\in0..18\), compute the real high inward carry
from the cyclic body, hence the true growth choice and both
head output sums. At the body start, use the actual low
carry from the head and actual delayed high digit. Compare
all eight first-period output symbols to the intended body
next phase; permit seam-port discrepancies if they nevertheless
coalesce in the actual G output. Check that the low carry
after the period resets to the cyclic path. A further whole
period then agrees automatically, since each nonconstant
body has a strict carry-reset column. When odd→even G adds an
ordinary pair, rotate the start alignment by minus one
relative to the new center cut; otherwise retain it.

This is an exact directed functional graph for the stated
fixed head length and pure periodic tail with sufficiently
many full periods. It has 1,198,368 possible vertices,
335,380 valid edges, all 438 body states represented, and
no directed cycle (maximum finite edge chain 11).
Hence this particular direct fixed-two-pair architecture
cannot persist indefinitely. This is not an exclusion of
longer, growing or nonstationary exterior caps, or of
other periodic bodies. No wider head search is included.

Standalone checker: \`node body.js\`. Independent replay
of all of the listed arithmetic graph counts and exact
terminal tables passed. No Lychrel existence conclusion.
