# All-calendar obstruction for stationary growth-epoch sign tapes in a strict bi-infinite bulk

This is a local bulk theorem only, without actual head, true center, or guard claims.

Let \(q_i\in\{0,\ldots,18\}\setminus\{9\}\), indexed on the two-sided integer line, and write \(x_i=q_i-9\), \(s_i=\mathrm{sign}(x_i)\). Strictness makes both carry directions at a raw cell agree with its threshold bit. The original ordinary interior maps therefore give exactly
\[
F:x_i' = 2x_i-10s_i+(s_{i-1}+s_{i+1})/2,
\quad
G:x_i' = x_{i-1}+x_i-(9/2)(s_{i-1}+s_i).
\]
These are ordinary interior equations only, where the growth clock is given; this theorem does not decide whether a clock is realizable at an exterior.

Suppose there is an infinite succession of macros \(GF^{r_t}\), \(1\le r_t\le4\), with all ordinary profiles strict at every clock. At every growth epoch assume the entire sign tape s is fixed at all indexed positions; G flips it, intermediate F clocks leave it flipped, and the last F restores it. The magnitudes may otherwise evolve arbitrarily in \(\{1,\ldots,9\}\). Then s is spatially constant, and the macro profiles eventually become the uniform scalar \(x=3s\) (raw6 or12).

Proof: write \(R=2^r\), \(d_i=s_ix_i\in[1,9]\), and let a prime mark the output of a macro. The signed affine formulas above, with one G then r F clocks using the opposite sign, yield
\[
x'_i=R(x_i+x_{i-1})+
(11R/2-10)s_i-(5R-1/2)s_{i-1}
-(R-1)s_{i+1}/2 .
\]
Hence the table for \(d_i'\) is:
- previous and current signs equal, next sign equal: \(R(d_i+d_{i-1})-9\);
- previous and current signs equal, next opposite: \(R(d_i+d_{i-1})+R-10\);
- previous sign opposite, next equal: \(R(d_i-d_{i-1})+10(R-1)\);
- both neighboring signs opposite: \(R(d_i-d_{i-1})+11(R-1)\).

For R=16 every expression is >9, using sum at least2 and difference at least -8. For R=8 a sign run of length >=2 cannot terminate: the second expression is at least14. Therefore any transition requires an indefinitely alternating sequence to its left; but the fourth expression is at least13 on an alternating triple. With constant signs R=8 forces all input d=1, output d=7; the next macro (R>=2) then gives >=19, impossible in an infinite sequence. Thus R=8 also never occurs.

For R=4 a sign run with length >=2 cannot terminate either. The last cell of such a run must satisfy \(4(d_i+d_{i-1})-6\le9\), so \(d_i\le2\). But the next, opposite-sign cell gives output at least \(4(1-2)+30=26\). Thus any transition forces indefinitely alternating cells to its left. At any alternating triple the fourth expression requires \(d_i-d_{i-1}\le-6\), impossible along an indefinitely long alternating ray with d bounded1..9. Therefore if nonconstant signs persist, R must be2 at every macro. For constant signs R=4 gives d' only3 or7; if a7 occurs its cell and predecessor are both >=3 and sum >=10, making any next macro output >=11 there. Thus an infinite constant-sign trajectory using R=4 immediately becomes all3 and must subsequently remain all3 under R=2. (No other R is permitted at all3.)

It remains to examine R=2 forever. The difference of successive time profiles \(\Delta_t=x_{t+1}-x_t\) satisfies exactly \(\Delta_{t+1,i}=2(\Delta_{t,i}+\Delta_{t,i-1})\) since sign tape s is fixed. By induction every integer component of \(\Delta_t\) is divisible by \(2^t\); its absolute value is <=18. Hence \(\Delta_t=0\) for t>=5, at all spatial positions simultaneously. Stationarity is now forced without any periodicity assumption on spatial sign tape.

For R=2 stationary, the table yields:
- within a sign run, before another same-sign cell, \(d_i+2d_{i-1}=9\);
- last cell of a run of length >=2, \(d_i+2d_{i-1}=8\);
- first cell of a sign run of length >=2, \(d_i=2d_{i-1}-10\);
- singleton sign run, \(d_i=2d_{i-1}-11\).

Any sign run of length >=2 that terminates must end d=6 preceded by d=1: its last value is at most6 by the second relation, and the first cell after it is positive only if the last value is at least6. Length2 is impossible because its first d=1 violates the third relation's parity. Length >=4 (including left-infinite) is impossible: the two preceding same-sign values would force the last four d to contain ...,4,1,6 with \(4+2d_{earlier}=9\), impossible for integer d. Length3 must be [4,1,6]. Its predecessor d must be7 by the third relation, hence that predecessor is a singleton (a terminating length >=2 run ends <=6). The prior value must then be9 by the singleton rule, and must also be a singleton. A singleton d=9 would require prior d=10, impossible. Therefore no run of length >=2 can terminate. An indefinite alternating ray to the left of any transition also cannot occur because the singleton recurrence would decrease d by at least2 at every alternating triple. Hence there is no sign transition at all. For constant sign the stationary relation \(d_i-3=-2(d_{i-1}-3)\) and boundedness in the forward spatial direction force all d=3.

This proves the stated arbitrary-calendar, arbitrary-spatial-tape obstruction. It does not apply when the sign pattern changes across growth epochs, when it shifts spatially, when raw9 is present, or when the finite exterior/center drive affects the local equations. In particular it is not a no-go for actual decimal Lychrel numbers.
