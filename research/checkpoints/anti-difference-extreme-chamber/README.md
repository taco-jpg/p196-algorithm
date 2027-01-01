# Anti-difference chamber between complementary matched extreme stocks

## Scope and theorem

This is an arbitrary-width **conditional nonrecurrence** result in the original decimal physical carry model. It rules out a persistent anti-reflected nonempty chamber between a left matched-zero stock and a right matched-eighteen stock, or its digit-complement dual, when the chamber remains in the following exact auxiliary representation at every F/G clock. No finite cap bound is imposed. It is not a general exclusion of anti-reflected bodies, interfaces that change species, or decimal Lychrel existence.

Write the ordinary folded raw chamber as
\[
q_i=9+y_{L-1-i}-y_i\quad(0\le i<L),
\]
where the padded L-digit auxiliary integer y has digits \(y_i\) ordered from least to most significant and \(R_L\) denotes fixed-width reversal. Let \(C_i\in\{0,1\}\) be the genuine carry bits for adding y to the digitwise nine-complement of its reversal, with chosen inlet \(C_0\). Set physical low/reflected carry ports \(l_i=1-C_i, h_i=C_{L-i}\). For the left 0, right 18 configuration the original strict extreme ports force \(C_0=1,C_L=0\). Thus, writing \(P=10^L\), \(D=y-R_L(y)\), necessarily \(D<0\).

The auxiliary output padded digits are those of \(z=P+D\), since the carry-out is zero. If the physical clock is flat F, the next chamber is Q(z) of width L. If growth G, its next chamber is Q(z) of width L+1, i.e. use z with a prepended zero. Here the newly paired ordinary cell comes from the first right 18 cell; that cell has low output digit 9. The left 0 cell contributes pending high digit 0. All these are original integer carry equations, not independent clock selections.

Extreme endpoint pairs can be removed from the chamber representation exactly when its raw endpoints are 0 and 18, merging one cell into each stock. Their auxiliary first-last digit difference is -9, and the shorter anti word has the same strict matched stock inlet/outlet. We may normalize by removing all such extreme endpoint pairs. The theorem concerns persistence of a nonempty resulting chamber with the same two stocks and physical ports.

## Derivation of the local map

The auxiliary output digits satisfy
\[
z_i=y_i+9-y_{L-1-i}+C_i-10C_{i+1}.
\]
Ordinary low digit emitted at the source cell is
\[
a_i=q_i+l_i-10l_{i+1}=9-z_i,
\]
and ordinary high digit is
\[
b_i=q_i+h_{i+1}-10h_i=z_{L-1-i}.
\]
For F, q'_i=a_i+b_i=9+z_{L-1-i}-z_i. For G, q'_i=a_i+b_{i-1}; use b_{-1}=0 at the left stock and a_L=9 at the right stock. Independently of physical total width or true-center location, this is exactly Q of the L+1 digit auxiliary word whose old low digits are z and whose new highest digit is 0. These computations apply only when all the cited ordinary cells and stock boundary ports remain genuine; there is no claim about a contact where a stock or the ordinary chamber ceases to exist.

## Signed endpoint descent

Let d_0=y_{L-1}-y_0. Since D<0, either d_0=-a with a>0, or d_0=0 with the first nonzero deeper difference negative.

First suppose d_0=-a, and normalize away any raw (0,18) leading/trailing pair. Then 1<=a<=8. The leading decimal digit in z=P+D is either 9-a or 10-a, while its units digit is a. This follows by writing D=-a*10^(L-1)+a+an interior signed difference of magnitude <10^(L-1). Therefore after an F clock which still has a strictly negative first-last difference, its new magnitude is one of 2a-9, 2a-10, and is strictly less than a. If the new first-last difference is positive, the necessary gate D'<0 immediately fails. If it is zero, see below. In particular no new removable extreme pair of magnitude 9 can occur during this negative nonzero descent. A G clock prepends zero, leaves units a, so the signed outer difference is still -a.

Now suppose d_0=0 and D<0. Let j>=1 be the number of initial equal mirrored digit pairs before the first nonzero difference. Then D=10^j D_r with D_r<0 and the first nonzero difference -a, 1<=a<=9; the units of D_r are a. Since D begins only at this deeper level, P+D starts with 9 and ends in j zeros. F therefore produces a positive first-last difference, violating the necessary next carry gate.

Under G the padded output 0(P+D) has first pair 0,0. If j>=2, its second pair is 9,0; hence its difference is positive and the next gate fails. If j=1, the second pair is 9,a, also positive unless a=9. In this exceptional equality case it has at least two leading equal mirrored pairs. If its next difference is nonnegative, the gate has already failed; if it is negative, the next F or G is excluded by exactly the previously established j>=2 case. No extreme trimming is applicable to an equal leading pair (raw9).

Consequently, once normalized, every clock preserving a nonzero negative outer difference and both stock boundaries either is G with unchanged a, or F with strictly smaller a. Entering zero outer difference allows at most one further G before failure. A perpetual actual orbit must have infinitely many F clocks: if all future clocks were G, every new leading digit would be 1 (sum of two w-digit padded integers is <2*10^w), and then units would increase by 1 modulo 10 on every step. They must reach 0, when the reversal has at most w-1 digits and the next reverse-add of a leading-1 number cannot grow width. Contradiction.

Thus no infinite actual orbit can retain the specified nonempty anti-difference chamber and fixed complementary matched extreme stock boundaries under arbitrary true physical clocks. The digit-complement dual follows by replacing y by P-1-y, reversing D's sign and exchanging both matched port types. The auxiliary evolution becomes z=D-1 with G prepending 9 in that dual orientation.

## Separate same-sign Opp-nine observation

If both boundary stocks are literal nine with fixed opposite carry ports (l,h)=(ell,1-ell), then instead C0=C_L=1-ell and z=ell(P-1)+D. The admissible ell is 0 for D>0 and 1 for D<0; D=0 permits either. F yields Q(z), G prepends 9ell to z, consuming the first right-stock ordinary cell. Equal auxiliary endpoint digits correspond to raw9, and can trim one endpoint from each side, preserving the Opp stock orientation when the physical ports agree. This is a different variable-sign module; the complementary matched extreme exclusion above does not apply.

For example, starting with y=50, G,G,F gives 045,9504,5445, respectively, with inlet ell=0,1,0. The entire resulting anti-difference word is nine because 5445 is palindromic. This is a local coalescent marker eraser, not a complete finite positive seed.

The companion program exhausts exactly a minimal signed rank-two same-Opp pulse architecture: starting with a four-digit auxiliary core whose first mirrored difference is nonzero, use G F^a G F^b (0<=a,b<=4), trim all equal endpoint pairs after each clock, require nonzero core throughout and return to width four with exactly one trimmed pair. It computes exact difference-state graph and greatest live set. Its negative result is only for that architecture, not general growing cores or clocks.
