# Four-phase peeled strict-GF arithmetic reduction

This is an exact conditional arithmetic construction, not a Lychrel proof. The unknown is one finite interior word whose guard below holds at every phase.

For a nonnegative integer (x<10^m), write (R_m(x)) for decimal digit reversal of its **m-digit zero-padded representation**. Thus (R_m(10^m-1-x)=10^m-1-R_m(x)).

## Two true decimal clocks
Take (0≤ A<10^m), and define
\[
n=10^{m+2}-(10A+2)
=9\cdot10^{m+1}+10(10^m-1-A)+8.
\]
It is an actual positive decimal number, beginning 9 and ending 8. Its reverse begins 8 and ends 9, with interior (10^m-1-R_m(A)). Put
\[
S=A+R_m(A),\qquad H=10^m+S.
\]
Then its first actual reverse-add result is
\[
n_1=19\cdot10^{m+1}-10S-3
=10^{m+2}+10(10^{m+1}-1-H)+7.
\]
Since (10^m≤ H<3\cdot10^m<10^{m+1}), this is a genuine growth clock, with leading 1 and trailing 7. Put
\[
J=H+R_{m+1}(H)+1.
\]
The second true reverse-add result is exactly
\[
n_2=10^{m+3}-(10J+2).
\]
If (0≤ J<10^{m+1}), this is a flat clock of the same length as (n_1), again leading 9 and trailing 8. Both source numbers (n,n_1) are nonpalindromic. Iterating this guarded map with (m\mapsto m+1) proves a single genuine decimal Lychrel seed if a finite initial (A) is found with all future guards.

## Peel two digits from both ends
Set (m=k+4), (0≤ B<10^k), and
\[
A=a\,10^{k+2}+100B+b,
\]
where ((a,b)) cycles through the four pairs ((69,97),(64,36),(51,05),(22,23)).
These are the natural outer A digit blocks associated with the known strictGF head8 cycle (n-folded G heads [17,5,0], [17,6,11], [17,8,17], [17,13,14]); the algebra below needs only the stated A blocks.

The reversal is
\[
R_{k+4}(A)=R_2(b)10^{k+2}+100R_k(B)+R_2(a).
\]
For the current phase let
\[
V=b+R_2(a),\quad e=\lfloor V/100\rfloor,\quad v=V\bmod100,
\]
and
\[
T=B+R_k(B)+e,\quad c=\lfloor T/10^k\rfloor\in\{0,1\},\quad D=T\bmod10^k.
\]
Because (T≤ 2(10^k-1)+1<2\cdot10^k), the carry c is precisely a bit. Then H has a three-digit leading block C, k-digit interior D, two-digit trailing v:
\[
C=100+a+R_2(b)+c,\qquad H=C\,10^{k+2}+100D+v.
\]
Consequently
\[
J=(C+10R_2(v))10^{k+2}+100(D+10R_k(D))+
  (v+R_3(C)+1).
\]
The exact table is:

| phase | a,b | V | v | e | C | C+10R2(v) | v+R3(C)+1 | next a,b | r | f | e' |
|---|---|---:|---:|---:|---|---|---|---|---:|---:|---:|
|0|69,97|193|93|1|248+c|638+c|936+100c|64,36|8|9|1|
|1|64,36|82|82|0|227+c|507+c|805+100c|51,05|7|8|1|
|2|51,05|20|20|0|201+c|221+c|123+100c|22,23|1|1|0|
|3|22,23|45|45|0|154+c|694+c|497+100c|69,97|4|4|0|

Thus the trailing block b' is forced regardless of B, c. The intended leading block a' occurs iff the following signed integer is in its padded (k+1)-digit range:
\[
\boxed{B'=(r+c)10^k+D+10R_k(D)+f+c-e'10^{k+1},\qquad
       0≤ B'<10^{k+1}.}
\]
Indeed (J=a'10^{k+3}+100B'+b') exactly by expanding the table. If the boxed guard holds, (J<10^{k+5}=10^{m+1}), so the preceding two-clock argument applies to actual decimal reversal-addition with no artificial leading zeros. Iterate k to k+1 and advance phase mod4.

A finite B satisfying every boxed guard would prove existence of a decimal Lychrel number. No such invariant or B is claimed here. A numerical orbit of arbitrary duration is not sufficient. No claim that arbitrary strictGF histories must start on the listed peeled blocks is needed for this existential construction.
