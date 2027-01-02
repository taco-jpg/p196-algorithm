# General same-width pal rank-s alias of the actual FG doubling family

This generalizes the independently obtained special case r=2s, a=r−2. It supplies finite safe undirected connections between pal trailing ranks, not an unbounded component.

Let s≥3, t≥1 and 1≤Δ≤s−2. Put r=2ts, A=r−Δ, a=A−1, R=10^r, X=10^A. The actual checked FG family
N=55·10^a(R−1)
satisfies the previously verified conditions d=r−a+2=Δ+3≥4 and a≥d. Its original path N→F→G→2N is safe. In particular M=2N=11X(R−1) has the literal digit word
10 9^(r−2) 89 0^A.

We construct an ordinary pal P_s with 10^s P_s samefold M.

Use a formal digit variable x, units first. Write

B=9+8x+9(x²+...+x^(r−1))+x^(r+1),
S=x^A B+B*,

where B* reverses the length-r+2 coefficient word. This S is exactly the full symmetric raw sum polynomial of M of true width L=A+r+2. Direct multiplication gives

(1−x)S=(1−x^r)[(1−x+9x²)+x^A(9−x+x²)].

Because 2s divides r, the polynomial 1+x^s divides 1−x^r. It is coprime to 1−x in rational polynomials, so 1+x^s divides S; the monic quotient P_s has integer coefficients (leading recurrence). Reciprocity gives a palindromic quotient of degree L−1−s. It remains to prove these coefficients are actual digits, not signed debt.

The raw word S in low-to-high order starts with [1,0] then 9s until overlap index A. Division by 1+x^s is the recurrence p_i=S_i−p_(i−s), with p_j=0 for j<0. Before overlap the quotient alternates s-blocks
[1,0,9^(s−2)] and [8,9,0^(s−2)].
Since r=2ts, A=r−Δ is in the last odd block at offset s−Δ≥2. Therefore for all A≤i≤r−1 the preceding p_(i−s) comes from the final even block and equals9. The raw overlap values at those indices are18, except for17 at A+1 if it is still before r; their differences are legal9/8.

At position r the preceding p_(r−s)=8, and S_r=16 for Δ=1 or17 otherwise, giving8 or9. At r+1 the preceding digit9 and S_(r+1)=18 give9. Beyond r+1 and before the last two raw positions, S_i=9 and p_i=9−p_(i−s), preserving legality. The final s quotient coefficients beyond its degree are zero by exact polynomial divisibility; in particular the last two raw positions do not create an illicit digit. The quotient starts with1 and is genuinely palindromic and positive. Consequently (1+x^s)P_s=S is exact equality of full raw words (true center included, both parities), so 10^s P_s and M share the same actual next integer. Both are safe nonpalindromes because of their nonzero leading digit and trailing zero.

The standalone checker validates all original clocks, widths, explicit polynomial quotient digits, palindromicity and actual common next at 135 representative (s,t,Δ) cases. The reasoning above proves the arbitrary parameters. Evaluation at x=10 also gives the useful exact identity
f(2N)=11(R−1)(X+9).
This cannot equal the first image of another original 55-family source 55(R′−1)(10^a′+1), by reduction mod5, and it cannot equal its doubled state (units1 versus0).

When r=2s and Δ=1, the quotient specializes to the independent known pal block
C_s 0^(s−3) rev(C_s), C_s=11(10^s−1).
For general r=2ts and Δ, this broader alias provides arbitrary larger rank options within the same actual numeric width. The original N can also have the independent rank-t′ Pal5 aliases when 2t′ divides r and t′≥d. Thus a Pal5-rank to Pal1-rank safe component edge grows actual width by one. No second unequal-time return link has been shown.
