# Two exact smaller-modulus overlapping ancestors of the k=1 overlap class

Let (S=10^r,r\ge3,P=10S,Q=100S-1), and ordinary (F(n)=n+R(n)). Put
[
A=(199S+992)(S-1),\qquad B=(599S+991)(S-1).
]
Then
[
F(A)=F((S+2)Q),\qquad F(B)=F((5S+1)Q).
]
These are actual same-width same-next identities, including arbitrary width (r), not formal quotient-only relations.

The exact decimal digit words (juxtaposition concatenation) are:
- (A=199\,0^{r-3}\,792\,9^{r-3}\,008).
- ((S+2)Q=100\,0^{r-3}\,198\,9^{r-1}\,8).
- (B=599\,0^{r-3}\,391\,9^{r-3}\,009).
- ((5S+1)Q=500\,0^{r-2}\,94\,9^r).

Reverse these words and add; the first common next is (1000S^2+90S-1=(10S+1)Q), the second is (1500S^2-415S+4=(15S-4)Q).

Using the disjoint cap identity (Phi(D)=D+10^{\operatorname{len}D}-R(D)), as long as (D<100S), gives
[
S+1\mapsto10S\mapsto110S-1,
]
[
5S\mapsto15S-5\mapsto55S+54\mapsto110S-1.
]
All source caps of each application below (100S), terminal (110S-1>100S). Thus two true literal clocks from (A), respectively three clocks from (B), reach the same actual (11P Q=110S Q). Initial modulus exponent (r), terminal exponent (r+2); actual width increases by 2. The first disjoint representatives are safe since their folded q profiles have a raw9 ordinary cell (or unequal endpoints). Their literal ancestors (A,B) have unequal endpoints. Subsequent disjoint cap rows are (1\pmod9), so their factor numerals cannot be palindromes (the palindrome criterion requires (D+R D=10^{\operatorname{len}D}-1)). Final (110S Q) has trailing zeros and nonzero leading digit. Therefore every stated clock is safe.

The smaller-factor carry selector of the previous checkpoint found these identities in the lag-one product of the exact cap-width descent temporal grammar generalized to target outer skew1. The digit proof here is independent of that finite search and holds even for both exponent parities. Its (t=0) pump has anti-skew zero on the smaller disjoint cap; (t=1) pump has skew (5(S-1)). The two explicit sparse representatives remove an irrelevant central digit redistribution of the greedy witnesses. The target family (11P(10P-1)) is shared, but a true path identifying a later state with one of these two ancestor families at a larger exponent is not proved. Hence no recursive closure or Lychrel existence claim.

## Exact additional birth into uniform raw9 with true center18

The disjoint representative ((S+2)Q) has folded raw pairs (9^m), true doubled center18, (m=r+1). For arbitrary (m), the exact original even-source G inverse graph for target (9^m,c18) uses states ((l,h,d)), where d is previous high digit:
1. start (0,1,1): q18 -> state2 or3.
2. (1,0,8): q0 -> state4 or1.
3. (1,1,9): q9 -> state5 (terminal allowed).
4. (0,0,0): q9 -> state6.
5. (1,1,0): q18 -> state2 or3.
6. (0,0,9): q0 -> state4 or1 (terminal allowed).

Each edge satisfies actual carry (h=\lfloor(q+h')/10\rfloor), output ((q+l)\bmod10+d=9), updated (l'=\lfloor(q+l)/10\rfloor,d'=(q+h')\bmod10). True even terminal requires (l=h,d=9). For example odd (m=2k+1,k\ge1), physical even source ((18,9)^k18) genuinely grows into target (9^m,c18) and source nonpal (raw9). All-extreme alternating source is palindromic and must not count as a safe ancestor. This is an exact finite birth language, not a bounded-root inverse cover.
