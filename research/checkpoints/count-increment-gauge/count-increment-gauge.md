# Exact corrected two-cap count-increment gauge (conditional renewal)

Let r≥1, e=r+1, X=10^r, choose integers δ,b with 1≤δ and b+δ≤8. Put
```text
a=(10-b-δ)X-(b+1), E=(b+1)X-(10-b-δ), B=a+E=(11-δ)(X-1).
```
Both a,B have true e-digit width, E is an e-digit padded cap. In literal decimal, these are
- a = (9−b−δ) 9^(r−1) (9−b);
- E = b 9^(r−1) (b+δ);
- B = (10−δ) 9^(r−1) (δ−1).

The essential corrected BOTH-orientation identities are
(E+R_e(a)=B+R_e(B)) and (a+R_e(E)=B+R_e(B)); equivalently each of (R_e(a)-a) and (R_e(E)-E) equals (R_e(B)=δ(X-1)).
The earlier one-orientation condition alone is not sufficient and is not used.

Let Y=10^d with d≥e, and R_m(Y)=1+Y+…+Y^(m−1), m≥1. Set D=aY+E. Then the original finite decimal integers
```text
N_m=D R_m(Y),   M_(m+1)=B R_(m+1)(Y)
```
have the same actual width md+e and exactly the same literal reverse-add successor. Their low-first base-Y blocks are respectively E, m−1 copies of B, a, and m+1 copies of B. The actual top coefficient has width e, so reflection aligns the e-digit caps and inter-cap zero gaps, including the adjacent case d=e. Both oriented outer sums equal the repeated B+R_e(B), hence the shared successor is exactly
(11(X-1)R_{m+1}(Y)).
It is odd, so both original sources are nonpal. For r≥2 the successor itself begins1 and ends9, as verified by the original-Lean bound in shared_safe.

This is an actual finite safe-component edge, NOT the missing edge needed for renewal. Precisely, if one can independently prove for every m≥1
```text
Connected(B R_m(Y), D R_m(Y))
```
then composing that genuine edge with the gauge gives
B R_m(Y) ~ B R_(m+1)(Y).
The first source is a single finite positive integer, and the connected values become arbitrarily large. The Lean theorem conditional_count_renewal proves existence of an original decimal Lychrel seed under exactly that explicit missing actual-link hypothesis. Neither multiplication nor same-width gauge alone is asserted to prove this hypothesis.

## Useful special role and present gap

For 2b+δ=9, write A=b+1 (2≤A≤5). Then a=E=A(X−1), B=2A(X−1), D=A(X−1)(Y+1). A symmetric scalar/plus-factor bridge would suffice if it lifts through actual overlapping widths. At r=4u,Y=10X,A=5 one has a related scalar samefuture role: y=11(X−1)(10X+1), 5y=f(100P) with literal palindrome P=(5445)^u0(5445)^u, and y,5y have identical folded sums. This was checked literally but is not used in the general Lean count gauge or claimed to lift. The selected scalar B=99990 reaches f(B)=109989, already violating the overlap scalar-lift guard, and does not hit the chosen D/f(D) before increasing beyond it. No actual B R_m↔D R_m join established.

## Verification

Original Lean4.19 exact source e04dd1ea71c5e0b7c1ba6f0a8974afedb27a479d independently strict + official lean4checker PASS, six printed endpoints common_next,left_num,right_num,count_edge,conditional_count_renewal,shared_safe all depending only on propext and Quot.sound. Uses the existing exact original-reversal block shell adapter and SafeComponent.original_positive_existence_of_unbounded_component.

Independent literal checker validates 12,096 gauges (r1..12, four d offsets, all valid b,δ, m1..7), 11,088 nonpal shared successors r≥2, 1,589,616 literal digits. It checks true widths, both reflected orientation identities, both nonpal sources, common literal next, and exact shared numeric formula. It does not check the missing actual-link hypothesis or all-time safety.
