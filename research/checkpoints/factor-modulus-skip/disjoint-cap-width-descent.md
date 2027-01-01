# Four-clock cap-width descent and one smaller-factor exclusion

This is a genuine finite all-parameter ancestry for the overlap source, not a recursive modulus descent or a solution to the Lychrel problem.

Write (F(n)=n+R(n)), (R) ordinary unpadded decimal reversal. For (Q=10^r,D<Q,D>0), and (ell=operatorname{len}D), the disjoint factor identity is
[
F((D+1)(Q-1))=(Phi(D)+1)(Q-1),quad Phi(D)=D+10^ell-R(D).
]
The source is palindromic iff (D+R(D)=10^ell-1); also (Phi(D)\equiv1\pmod9). This identity follows from the padded complementary blocks (D\,|\,(Q-1-D)): their reverse equals ((Q-1)(10^ell-R(D))).

## Actual ancestor for each (m=4k+4)

Let (P=10^m,Q=10P) and (k\ge0). Concatenated decimal words below use exponents for repeated blocks, not numerical powers. Put
[
D_0=3(90)^k9\,0^{2k+2},\quad
D_1=13(90)^k8(09)^k07,
]
[
D_2=43P/10-24,quad D_3=75P/10+52,quad D_4=15P-5.
]
These satisfy (D_{i+1}=Phi(D_i)) for (0\le i<4). For (i=0), direct word subtraction gives (D_0-R(D_0)=D_1-P): the low half is all zeros, and the reverse is (9(09)^k3). For (i=1), the middle block of (D_1) is palindromic, so the difference is ((13-70)P/10+(7-31)=-57P/10-24). The word for (D_2) is (42\,9^{m-3}\,76), with reversal (67\,9^{m-3}\,24); difference (-25P/10+52). The word for (D_3) is (75\,0^{m-3}\,52), with reversal (25\,0^{m-3}\,57); difference (5P-5). The last three differences use (10^{\operatorname{len}D_i}=10P); the first uses (P).

All four source caps are strictly below (Q), and their factor numerals undergo four actual original clocks. Initial width (2m+1), terminal width (2m+3). Initial (D_0+R(D_0)\ne P-1) since the outer digit sum is (3), not 9. Intermediate disjoint caps are (1\pmod9), hence nonpal by the displayed disjoint criterion. Terminal is ((15P-4)(10P-1)), endpoints unequal. The literal replay checks 124 original transitions for (k=0..30); the formula above proves all (k).

## Exact finite inverse grammar

For a same-width (Phi) step on (ell)-digit cap, (D<R(D)). Leading digit (a>0) and last digit (b\ge a). New last digit is (b-a<b), so at most 9 consecutive fixed-width steps. A cap width entry is (D'=1|T), with (T) a padded nonnegative anti-skew of the previous width. To synthesize ancestors reaching skew (5(P-1)) at current cap width:
1. Read folded cap digit pairs ((a,b)), leading (a=1), and require the final row after (t=0..9) fixed (Phi) steps to have first difference 5 and all inner pair differences 0.
2. Each fixed step is (D+\operatorname{comp}(R D)+1); paired raw coefficients (a+9-b,b+9-a). True initial cut low carry1 and high outgoing0. Enumerate inward high carry0/1 and check outgoing high, low carry exactly. At even/odd true center require cut carries equal (center raw9).
3. Entry anti-skew (T) pairs are shifted: delayed previous low digit and current high digit. Signed skew coefficients are opposite; normalize with borrow in ({-1,0}), true outer borrows0 and terminal match. For odd full width, final pair uses the true center digit; for even full width, tail center must be 0 or9 with matching borrow. Leading signed coefficient (-9) excluded (previous numeral leading nonzero). If previous cap even, require some skew magnitude <9 to permit a nonpalindromic factor; if odd, its center prevents paired digit sums all9.

The exact reachable temporal stack graph at t=2 has 59 vertices / 131 edges and 46 recurrent coaccessible vertices. One pump: root digit pair (1,7), then (3,0), loop [(9,9),(0,0)] repeated k, true odd center8. Tail signed LSD skew coefficients are -3 then [-9,0]^k then -9; choose previous high digits to be their negations and all low digits zero, giving (D_0). This proves the pump independently of finite simulations.

## One smaller overlapping factor test

Here precursor width (2m+1) has raw anti prefix length m and center digit9. For exponent (r=m-1\) (m≥6), a one-side modular reembedding requires each residue column total (t_j=10c_j-c_{j-1}), cyclic (c_j\in[0,3]). The initial residue pair 0/2 contains raw sums (q_0,q_2,18-q_0), with first digit nonzero interval adjustment; residue 1 is self with total (q_1+9). Enumerate (c_0,c_1,c_2,c_{r-1}). For interior pair j and j*=m+1-j, raw totals (x=q_j,z=18-q_{j-2}) give pair sum x+z and individual interval sums. Carry state ((a,b)=(c_{j-1},c_{j*})) transitions to ((c,d)=(c_j,c_{j*-1})) iff (10c-a,10b-d) meet intervals and sum. A two-column buffer suffices. At terminal, anti-reflect the remaining one or two symbols: for even m finish distinct center-pair and require c=d; for odd m first process q_center9 then self residue t=10b-a=18-q_{(m-3)/2}. This is exact finite factor projection product, retaining the true center and leading digit constraints.

Across t=0..9 the only nontrivial product is t=2 (4 states, 3 arcs), zero terminal paths; t=3 one state no arcs. Thus no smaller-factor r=m−1 reembedding in this narrowly defined disjoint-cap descent grammar at m≥6. This does not exclude wider overlap ancestry, later common futures, or other cap skew classes. No J widening performed.