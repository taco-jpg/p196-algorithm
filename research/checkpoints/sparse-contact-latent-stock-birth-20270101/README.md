# Corrected-density sparse marker renewal: exact contact and latent-stock birth

Agent 1114, 2027-01-01. Paper proof and independently executed exact integer replay. NOT a Lean-checked theorem and NOT a Lychrel existence certificate. No cap-grid widening. The bound n+rev(n)<=2n is false; the actual head potential yields 2G-T<=3. The seven-clock calendar below is not excluded by density. Prior 14-clock physical carry/terminal identities and stock loss are unchanged.

## 1. Arbitrary-gap, arbitrary-count contact substitution

Write folded raw coefficients outside to center. Let A=(16,16). For r>=1, g_1,...,g_(r-1)>=1, b>=6, take the odd source

    A 0^g1 A ... 0^g_(r-1) A 0^b (4,4), true raw center 0.

The genuine physical calendar is GFGFGFF. At time 7 the row is even, with body

    A s_1 B(g_1) s_2 ... B(g_(r-1)) s_r A,

followed by 0^(b-4) (1,14,2,3,14). Here e_i=[g_i=1], e_0=e_r=0, s_i=5(e_(i-1)+e_i), and

    B(1)=(9,9), B(2)=(17,12,17), B(g)=A 0^(g-3) A for g>=3.

All eight physical integers are nonpalindromes for the digit-split seed described below. In particular A 0 A 0 A creates A 5 9^2 10 9^2 5 A, with both new 9-runs opposite-carry. Separate such triples by gaps >=4: at time 7, each triple contributes four fresh opposite-port 9 cells. A run of adjacent length-one gaps of length h>=2 contributes exactly two opposite-port 9^2 reservoirs at its ends, not h persistent reservoirs; its internal gaps are matched. Isolated length-one gaps are matched. Thus an arbitrary number of independent triple clusters gives unbounded total neutral-stock birth, without claiming eternal survival.

### Exact proof of the seven-clock body

For a symmetric full raw row w, carry bits are c_0=0, c_(i+1)=floor((w_i+c_i)/10); normalized digits d_i=w_i+c_i-10c_(i+1). Append leading 1 exactly when c_L=1. For folded q, a_i=c_i, b_i=c_(L-i), l_i=(q_i+a_i)%10, h_i=(q_i+b_(i+1))%10. F outputs l_i+h_i. G outputs 1+l_0, then l_i+h_(i-1); the actual reflected digit indices determine the terminal and center.

Let missing gap flags be zero. At t0, tiles are (16,16) separated by 0^g. At t1 and t2 they become (7,14,7) and (15,8,15), separated by 0^(g-1). Each 0 resets its incoming carry; adjacent tiles at g=1 have exactly the same boundary digits needed by the formulas.

At t3 the body is 6, then tiles (14,14) joined by bridges 12 for g=1 or (6)0^(g-2)(6) for g>=2, then 6. At t4 the body is 13, tiles (9+e_left,9+e_right), bridges 6 for g=1 or (13)0^(g-2)(13) for g>=2, then 13. Indeed every 14 has one ordinary incoming high carry within its pair and one extra iff its adjacent bridge was 12.

At t5 the body begins and ends (4,4). Marker centers are e_left+e_right. Its bridges are (7,7) for g=1, (4,8,4) for g=2, or (4,4)0^(g-3)(4,4) for g>=3. For the t4 tile, the two external carry inlets are 1-e_left and 1-e_right, and both internal carries are 1. Its normalized streams are l=(0,e_right) and h=(e_left,0), so the G center is e_left+e_right exactly. Direct bridge normalization gives the stated three bridge classes (including g=2's joined 13 pair). At t6 all body values from t5 are <=8, so both carry streams within it vanish and F doubles them. At t7 a center has 2(e_left+e_right) and receives one high carry per incident g=1, producing 5(e_left+e_right). Bridge (14,14) gives (9,9), (8,16,8) gives (17,12,17), and the remaining (8,8) blocks double to (16,16). These identities prove the body for every gap list by direct concatenation, with no finite-width extrapolation.

For each t=0..7, the terminal after the body is:

    t   remaining zero stock   suffix             true center
    0   b                      4,4                0
    1   b-1                    4,8,4              even
    2   b-1                    8,16,8             even
    3   b-2                    8,15,15            16
    4   b-2                    17,11,12           14
    5   b-3                    8,10,5,8           even
    6   b-3                    17,0,11,16         even
    7   b-4                    1,14,2,3,14        even

This follows by the same normalized digit formula at the true center, with zero carry reset across the gap; b>=6 gives at least two zeros throughout. The genuine heads are 16,7,15,6,13,4,8,16. At G, the units digit of the result is 6,5,3 respectively, while its leading digit is 1. At each F the input has a coefficient >=10 (in the body at t1 and t3; in the terminal at t5 and t6). An F image can be palindromic only with all source coefficients <=9: equality of mirrored output digits forces the corresponding two bit carries to agree, then induction from the outside forces all carry bits zero. Hence all actual successors are safe. The seed realizes each paired coefficient q as digits min(q,9) and max(q-9,0), with the true central digit c/2. Its outer pair (9,7) is unequal.

## 2. Arbitrarily long actual neutral corridor born from a different species

Let P=(1,1,0,7,18,18). Place one or more packets P^k, k>=8 independently, between the same exterior A and true terminal (4,4), center 0. Use independent zero gaps >=40 between every packet and the exterior/terminal. The genuine calendar through age 12 is GFGFGFFGFGFG. All 13 integers are nonpalindromes for the same seed realization. At t9 every packet has transformed into

    (16,15,15,8,12,18,18,8) 9^(6k-9) (16,9,2,4,13,8).

The block begins at its original absolute folded position, and has length 6k+5. Its long neutral corridor has actual opposite ports (0,1). At t10 and t11 the exact block is respectively

    (7,13,12,14,11,12,18,17,18) 9^(6k-10) (6,6,12,6,8,12,8),
    (15,7,6,10,4,6,18,16,17) 9^(6k-10) (13,13,4,13,17,4,17).

At t10 the ports are (1,0). At t11 they are (1,1), despite the still identical 9 corridor. Consequently the t12 G turns its retained core into zero stock:

    (6,13,13,7,5,10,15,16,15,8) 0^(6k-11) (4,8,8,8,12,12,12,8).

Thus this gives an unbounded transfer of latent nonuniform stock into genuine opposite-port neutral stock, but the stock cannot be used indefinitely on this head calendar.

### Uniform proof, not a sample extrapolation

For a representative with k=8 and both zero gaps 40, choose the folded cut i=2+40+24. In all thirteen exact physical rows the six letters on either side of the cut are identical. Let W_t be the six letters starting there. The two actual carry bits agree at both endpoints of W_t, and the normalized backward digit immediately before the cut equals the final backward digit of W_t. The following table gives W_t, the common pair of carries, and that digit:

    0  1,1,0,7,18,18    (1,0) 8
    1  10,2,1,7,16,18   (1,1) 9
    2  1,5,2,15,13,18   (1,0) 8
    3  10,6,7,8,10,13   (1,1) 4
    4  1,13,14,17,1,8   (0,0) 8
    5  9,5,9,13,9,9     (1,0) 9
    6  9,12,9,6,9,9     (0,1) 0
    7  9,4,9,14,9,9     (1,0) 9
    8  9,14,14,4,4,9    (0,1) 0
    9  9,9,9,9,9,9      (0,1) 0
    10 9,9,9,9,9,9      (1,0) 9
    11 9,9,9,9,9,9      (1,1) 0
    12 0,0,0,0,0,0      (0,0) 0

Insertion lemma: insert W_t at this cut and its reflected copy in the full raw row. The carry streams are unchanged outside the insertion and repeat identically within it, by the matching endpoint bits. F pairs corresponding digits and inserts W_(t+1). G pairs shifted digits; the backward digit equality at the join ensures the two seam pairs are also unchanged and the inserted block is exactly W_(t+1). The cut is away from both true ends, and insertion adds equal lengths to both halves, so neither the actual overflow nor center formula changes. The same endpoint data apply after any number of insertions. This proves induction simultaneously on time up to 12 and arbitrary k>=8. The base rows and actual insertion identities are checked by replay.py using ordinary integer arithmetic. The finite computation here supplies the local block certificate, not an inference from a finite collection of k values.

Zero runs reset carry. On F the support of an interior packet can expand by at most one cell per side, and on G by at most one to the left and two to the right, in outer-index coordinates. Two separated packets therefore consume at most 2T+G gap cells through a calendar of length T, G growth steps. Here this is <=30; independent gaps >=40 ensure no contact between different packets or either genuine terminal. Inserting any additional zero into the untouched middle of any gap preserves the carry bits and adds one output zero at each clock. Thus disjoint packet copies glue with arbitrary repeat counts and gap lengths. For safety, the exterior follows the explicitly verified head/outer-body rows of the one-tile orbit, with high witnesses in the true terminal at F clocks with all-low exterior. The actual G source heads are 16,15,13,16,15,13, never 11. Replay checks the literal base safety and all separation/inserted-block data. No fictitious calendar or periodic approximation of the true center is used.

## 3. Status and verification

Both mechanisms replenish stock during a finite macro, not a closed class. In the second mechanism the two opposite-port stages are followed by a matched-port stage and conversion to zero; no return to P^k has been established. No autonomous regenerative cycle, unbounded backward genealogy with bounded finite root, or all-time safe class has been found. The next obligation is a genuine physical cross-family return that regenerates latent P material or recharges contact clusters before stock is lost. Do not count either finite macro or the insertion lemma as an existence theorem.

Executed replay.py: PASS 881 contact families / 6167 clocks and 60 latent families / 720 clocks, plus 13 actual carry/period cut certificates. The arbitrary-parameter arguments are the compositional proof and exact insertion lemma above, NOT the random replay. Lean 4.19 executable unavailable; no Lean compilation, axiom audit, or accepted formal theorem is claimed. No sorry/admit/native_decide or custom axioms introduced.