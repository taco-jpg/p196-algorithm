# Nonuniform cyclic carry compensation: arbitrary odd rank through seven clocks
2027-01-01; continuation of partial_halo.md, agent #1122. Exact paper proof and actual digit-array replays; no Lean kernel acceptance, no all-time renewal.

## Scope and physical setup

For every odd R>=9 and h>=0 construct a positive finite seed n divisible by 9 but not M=10^R-1. Its original F^j(n) is divisible by M for every j=2,...,7; all states j=0,...,7 are nonpalindromic, and the calendar is GFGFGFG, with real widths W+ceil(j/2). Distinct seed geometries coalesce exactly at clock 2. Unlike previous compensation, the sixth outgoing tape has a genuinely nonuniform raw cyclic histogram: repair uses numeric cyclic carries, not raw equal counts. This is not an arbitrary-depth or all-time claim. The present source rank is 1 (modulo 9), not an arbitrary m.

Use the three-island reduced symmetric q word of partial_halo.md: W=tR, t odd, central length R of 4 at p=(t-1)R/2, left medium island 6^(L-1)7 at a=3R, reflected right medium, L=(R+1)/2, otherwise 8. Put q0=17 at both exterior endpoints, leaving all other q equal to d. Additional isolated runs of 7 of lengths 1,2,R-1,R have arbitrary starts, with >=6 blank sites between them and other interfaces. Add runs in reflected pairs. Work in cyclic integer polynomials Z[z]/(z^R-1). Let U(z)=sum z^i, i=0..R-1; U0=(10^R-1)/9. Write P equiv Q when P-Q is an integer multiple of U(z). Let D=z^(L-1)+z^(L+1), E=2+2z+D.

## Exact physical response of variable-length 7 runs

For one run 7^l in background 8, origin at its start, first five clocks GFGFG (the real head determines these clocks). At t=1 q is 15 at 0,l and 14 at 1..l-1, elsewhere 16; at t=2 it is 12 at 0,l and 10 interior, elsewhere 14. No carry changes at either clock. At t=3 its q is 8 at 0,l+1, with 6 at 1 for l=1; for l>=2 it is 4 at 1,l and 2 at 2..l-1. Elsewhere q=10. Hence the carry holes H3 are precisely [0,l+1]. At t=4 the q profile at -1 and l+2 is 1, at 0,l+1 is 17; for l=1 middle is 12, for l>=2 middle endpoints 1,l are 8 and remaining interior 4, elsewhere 2. So the carry gains P4 are {0,1,2} if l=1, otherwise {0,l+1}. The local tape at t=4 is symmetric relative to its run center (indeed every q!=9).

At t=5 the q profile (relative origin, including sites -1 and l+3) is:
  l=1: 3,9,11,11,9,3;
  l=2: 3,9,16,16,16,9,3;
  l>=3: 3,9,16,12,8^(l-3),12,16,9,3.
The literal outgoing low-to-high tape has ones at {1,2,3}, {1,2,3,4}, or {1,2,l,l+1,l+2}, respectively. The initial 9 has inlet 0 and the terminal 9 has inlet 1. Thus the t=5 tape is NOT symmetric. All formulas follow from actual G on symmetric tape q'=(1+z)(q-9b), actual F on symmetric tape q'=2(q-9b)+(z+z^-1-2)b, and the final literal scan. The six-site spacing isolates these stencils, including the true physical terminal and center of the unchanged three-island source.

The base t=3 holes and t=4 gains are exactly those in partial_halo.md: B3=tU-E, B4=U+E+D. Base B5=U+1+5z+z^2. To check the last identity without a numeric scan: its two exterior carry sites are 1,W+1; the central four are p+1,p+2,p+R,p+R+1; the left medium sites are [a+1,a+L-2] and a+L+1,a+L+2; the right medium sites are their width-(W+3) reflections. Their aggregate is the claimed B5. These sites are exactly the q5>=10 positions: central q5 at p+1,p+2,p+R,p+R+1 is 10,11,11,10; medium q5 has left segment 10,11,11,12^(L-5) at [a+1,a+L-2], then 7,4,12,10 at a+L-1..a+L+2; the other sites near the medium are <=5. The head q5 starts 8,13,5,2,4, so the exterior sites are exactly as listed.

## Simultaneous histogram equations, four run lengths

Denote histograms of starts for singleton, length 2, R-1, R runs by S,T,V,H, and A=S+T+V+H. Let I be the sum of actual run indicators and J the sum of endpoint monomials z^(start+l+1). Then (1-z)I=A-z^-1 J; hence if I=K U, J=z A. The added H3 holes and P4 gains are therefore zI+(1+z)A and (1+z)A+zS. Exact uniform B3 and B4 are achieved by
    I=K U; (1+z)A equiv -E; zS equiv -D.
Choose S=2U-z^-1 D. For odd R solve (1+z)An=-E by
    An_j= - (sum_{i=0}^{R-1}(-1)^i E_(j-i))/2.
All coefficients are integers (sum E=6 even), An_j=An_-j. Put A=C U+An. The free variable T can be ANY nonnegative integer histogram satisfying T_j=T_(-2-j), with even fixed-point count T_(R-1). Set
    V=z(S+(1+z)T),
    H=A-S-T-V.
Choose C sufficiently large, then increase by one if needed so H0 even. Every coefficient nonnegative. S,T,V,H each has reflection symmetry j->-l-j for its own length l. In particular S fixed point L-1 has even count, V fixed point L has even count because V_L=S_(L-1)+T_(L-1)+T_(L-2), and those T counts agree. The sum S+T+V=(1+z)S+(1+z+z^2)T is symmetric under j->-j. Thus H has the required symmetry. Since the length R-1 indicator polynomial is U-z^-1, I=S+(1+z)T+(U-z^-1)V+U H=(sum V+sum H)U. Exact arbitrary independent mirrored placements are realizable.

The B5 carry contribution from ALL new runs is
    (z+z^2)A+(z^-1+1+z)J-(z+z^2)S-z^2T.
Indeed the generic two-endpoint stencil {1,2,l,l+1,l+2} double-counts 1,2 for singleton, and 2 for length two. Hence, modulo integer multiples of U(z),
    B5 equiv 1+5z+z^2+(1+2z+2z^2)An-(z+z^2)S-z^2T.
This exhibits a new independent control variable for sixth-clock carry debt without disturbing the earlier four uniform tape conditions. For comparison, in the previous family with no length-(R-1) runs, T is constrained by (1+z)T equiv -S, H equiv -2, and B5 equiv -1+z-3z^2-z^L-z^(L+2), yielding the nonzero seventh-clock residue 7*10^(R-1)+9999*10^(L-2)+920. Uniform B5 is in fact impossible in the broader present family: T has symmetry j->-2-j, so z^2 T is invariant under j->2-j, whereas the displayed previous residual has unequal 0 and 2 coefficients (and distinct D sites for R>=9). Differences in T cannot remove this antisymmetry. This is an obstruction to RAW uniformity, not to numeric rank retention.

## Numeric cyclic repair, without a giant coefficient grid

Let x=10^-1 in Z/U0. Since R odd, gcd(11,U0)=1, and U0 is odd. For actual flat clock of width W5=W+3, the physical reversed internal tape K5 is sum b_i*10^(W5-2-i), final b=0. Therefore
    F^7(n)=2F^6(n)-99 K5,
and M divides F^7 exactly when U0 divides K5, or B5(x)=0 mod U0. (gcd(M,99)=9.) No symmetry assumption about the actual tape at clock 5.

Put Z=1+5x+x^2+(1+2x+2x^2)An(x)-(x+x^2)S(x) mod U0. Take T=2 z^-1 P for a nonnegative symmetric cyclic polynomial P, and require P(x)=Z/(2x) mod U0. This controls any modular debt target, not just zero, while all earlier exact histogram balances are unchanged.

Construct P with bounded-size coefficients explicitly. Let target be Y, g=gcd(99,U0), choose e=Y mod g and y in [0,U0/g) solving (99/g)y=(Y-e)/g mod U0/g. Write y in its ordinary R decimal digits y_j. With symmetric monomials S_a=z^a+z^-a, including S_0=2, at x we have
    99*10^j = 10 S_(j+1)(x)-S_j(x) for 0<=j<=(R-3)/2;
    99*10^j = 10 S_a(x)-S_(a+1)(x), a=R-j-1, for (R-1)/2<=j<R.
Here S_L=S_(L-1) in the cyclic ring. These are literal two-term cancellations using x=1/10 and 10^R=1 mod U0. Summing y_j times these symmetric polynomials and adding e gives a symmetric signed P0 with P0(x)=Y. Add a uniform nonnegative shift to make every coefficient nonnegative; evaluation of U(z) is zero mod U0. T then has all even counts, V has the correct fixed-point parity, and all four histograms above are finite and constructive. No enumeration of amplitude or cap grids. The coefficients remain bounded independently of R: each basis monomial participates in only a bounded number of these local difference terms, and all y_j<=9.

## Actual source, width and safety

Let Acount=sum starts over all four species. Choose t smallest odd >=4*Acount+21 with 8t-6-K divisible by9, plus18h. Such t exists within18 consecutive integers, and K is even since the reflected runs have even total length and R odd. Hence 18 divides 8t-6-K. Greedily place one run from each reflected pair starting after5R, at its required residue, with at least6 blank sites from preceding run, then reflect. Each pair costs at most 2R+5 positions on the low side, and p>= (2*Acount+10)R; with R>=9 this leaves at least six guard positions from the center. (There are Acount/2 pairs.) Reduced d aggregate is (8t-6-K)U. Set q=d with outer endpoints replaced by17. Realize q by digits floor(q_i/2), ceil(q_i/2) on the low and high mirrored sites, center d/2, with head9 and units8. Since F(n) mod9=2n mod9 and q total divisible by9, n divisible by9. If n divisible by M, redistribute one unit at mirrored index1 from high to low, changing n by 10-10^(W-2), nonzero mod M for R>=9, without changing q or rank1. This ensures actual rank gain. Adding 4 and5 at the mirrored index2 pair (q=8->17) gives another positive finite rank1 seed with identical D0=q0-9b0, therefore actual same-next at q1 and exact coalescence F^2. All these are genuine decimal numerals.

The first G makes F^2(n)=11D0(10) divisible by M, as in partial_halo. The unchanged B1,B2 and new B3,B4 are uniform, so F^j(n) divisible M for j=2..6. The modular B5 repair implies F^7(n) divisible M. Exterior guard 8 beyond q0 ensures heads 17,8,17,8,17,8,17 from the literal carry recurrence (the head-neighborhood traces are independent of all remote islands through these clocks). Thus actual calendar GFGFGFG, growth4, every prefix satisfies 2G-T<=1. Every G head17 excludes palindrome by the original overflow palindrome criterion. Every flat has a carry (q1 interior16, q3 interior10, q5 second coefficient13); original flat criterion excludes palindrome. Source endpoints unequal. Width and true center are retained. No density argument.

## Verification and next obligation

cyclic_carry_repair.py implements the exact constructive histogram algorithm, then independently builds the literal decimal digit arrays, scans ordinary carries, computes actual widths and canonical residues, checks all eight states and coalescence. Executed R=9,11,...,23 and h=0,1: 16 parameter cases, 128 actual states, all passed, source widths 162405..1134205. Nonuniform B5 histograms explicitly matched predicted counts (e.g. R=9 range 2209..2502). These are exact digit-array replays, not giant integer-string reversals or proof of universal quantifiers. No Lean executable in this environment (checked which lean); no new kernel-accepted statement, no custom axioms, no modification of original definitions.

The genuine remaining obstacle is not another finite residue. Need a closed family of actual words with repeatable physical rank/stock regeneration; the local compensation variables are chosen in a finite initial word and cannot be reselected after coalescence. The new modular lifting mechanism removes a previously artificial raw-uniformity restriction and gives an exact surjective carry-control direction. Next pursue whether its independent degrees of freedom admit a recurrent contact macro with an actual stock/width inequality and true terminal. No all-time proof obtained. P196 remains open.
