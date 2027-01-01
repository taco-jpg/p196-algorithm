# Mixed signed coefficient recentering

Let (X=10^m). Work in the genuinely separated regime with the decimal
integer (N=A X^2-BX+C) (sign 0) or (N=A X^2+BX-C) (sign 1),
(A,B,C>0). Set (a=\mathrm{digits}(A-1)) in sign 0 and
(a=\mathrm{digits}(A)) in sign 1, (P=10^a\ll X). All reversals
(R=R_a) below are padded to this exact cap width. The lower caps
(B-1) and (C-[s=1]) are in ([0,P)).

## Exact coefficient map and reblock

In sign 0, decimal blocks are ((A-1),X-B,C), so reverse-and-add yields
[
A^*=A+R(C),\quad D=P-B-R(B-1),\quad E=C+R(A-1)-P.
]
In sign 1, blocks are (A,B-1,X-C), so
[
A^*=A+P-R(C-1),\quad D=B+R(B-1)-P,\quad E=R(A)-C.
]
The original output is exactly (A^*X^2+DX+E). These formulas use the
usual padded block reversal identity; complementing a low block
(X-b=(X-1)-(b-1)) gives its reversed long nine stock explicitly.

If (D,E) are nonzero and have opposite signs, the next state is again
mixed. Write (B^*=|D|,C^*=|E|), sign (s'=\mathbf 1_{D>0}).
If (10^{2r}\mid A^*) and (10^r\mid B^*), reblock exactly:
[
X'=10^rX,\quad A'=A^*/10^{2r},\quad B'=B^*/10^r,\quad C'=C^* .
]
If (2r\le a), the discarded cap digits force
(C^*\le10^{a-2r}) and (B^*/10^r<10^{a-2r}) when nonzero
(up to the endpoint convention (C^*-1) in sign 1).
Indeed the most significant (2r) digits of (C) and (R(A-1))
in sign 0 are complementary by (A+R(C)\equiv0\pmod {10^{2r}});
in sign 1 the leading (2r) digits of (C-1) and (R(A)) agree.
Likewise (B+R(B-1)\equiv0\pmod {10^r}) forces the two leading
(r)-digit prefixes of (B-1) and (R(B-1)) to be complementary.
The endpoint residue zero case is included by using residues
((-u\bmod M)), ((u-1)\bmod M), whose sum is (M-1).

Every separated mixed state is nonpalindromic: in sign 0 the new signed
constant (E<C), hence cannot equal (2C); in sign 1 the new constant
(E>-C), hence cannot equal (-2C). Equality (N'=2N) would force equal
constant coefficients, since the bounded coefficients are separated by
large (X). This argument covers sign stays as well as flips.

## Alternating-sign-only obstruction in two specified bands

The exact [alternating-band-check.js](alternating-band-check.js), blob
`aab2d0ff96933c42ba39aeb6c7a35bb33d03504b`, independently Node replayed,
contains a genuine B-only period-18 recurrence with total growth 8 and
recenter 4. This is NOT an actual complete coefficient recurrence.

Let (U=A-1,V=C) in sign 0 and (U=A,V=C-1) in sign 1. Put
(M=10^{2r}). For alternating sign flips:
[
\begin{array}{ll}
0\to1:&MU'=U+RV+1,\quad V'=P-1-V-RU,\\
1\to0:&M(U'+1)=U+P-RV,\quad V'=RU-V-1.
\end{array}
]
In this strict flip case the physical high growth word **1101 is
impossible**, independent of cap widths and recenter choices. On a
growth the new true (U) has leading digit 1 and the new padded (V)
has leading digit 0, including after a legal reblock: high trimming
does not change the leading digit, and the exact valuation shrink
bounds the low cap to at most the previous normalized scale.

Consider the four-clock pattern 1101, with second growth output
(U_2,V_2) of width (a_2) and scale (P_2=10^{a_2}).
If the second step is 0→1, its true growth from a leading-1 (U_1)
forces the units of (V_1) to be at least 8. The units of (V_2)
are then 0 or 9. Third step 1→0 does not grow, so
(R(V_2)\ge U_2), forcing units (V_2=9) (the padded leading
digit of (U_2) is 1). The next high (U_3) has leading digit
at most 2; (V_3=R(U_2)-V_2-1) has units 1. Thus the fourth
step 0→1 adds less than .3 of its cap scale to a high less than
.3 of that scale; it cannot grow.

If instead the second step is 1→0, its growth forces units
(V_1\le1). The units of (V_2) are 0 or 9. Third step 0→1
does not grow, forcing units (V_2=0), high (U_3) leading
at most 2, and units (V_3=8). Then fourth step 1→0
has (A^*=U_3+P_3-R(V_3)<.5P_3), again no growth.
Legal recentering on the middle steps preserves the relevant leading
and units digits, so it does not evade either argument.

The checker builds the exact temporal middle-amplitude graph for
(B'= (P-B-R(B-1))/10^r>0), (r\in\{0,1\}), width offset
0..2 and actual residual center. At three spatial pair levels the
quotients are 27/97, 282/1157, 2666/12626 (states/edges).
The productive true-terminal calendar graphs for absolute bands
[6,8] and [7,9] have 27/36 and 25/32 respectively. Filtering
the forbidden word 1101 leaves zero productive cycles in BOTH.
This rules out only these two width bands for a periodic
alternating-sign-flip mixed coefficient architecture. It does not rule
out variable sign stays, other widths, variable contact, or Lychrel
existence.

## Actual variable-sign finite rank gain

The independent Node replay of
[variable-sign-open-rank-check.js](variable-sign-open-rank-check.js),
exact blob `7142022e8ac970687768032e7f1c950fdbb8d11d`, verifies
ten literal cases (both signs, m=10/12/20/50/100), 90 physical
reverse-and-add clocks, true widths, both mixed signs and every
coefficient equation. The coefficient equations and fixed separated
cap bounds prove the same identities for all integer m≥10:

[
33000400 X^2+767800X-940510
\xrightarrow{9}
97174440(10X)^2+767800(10X)-6551732,
]
[
31090501 X^2-767800X+99919390
\xrightarrow{9}
92752231(10X)^2-767800(10X)+12126719.
]
Both have one genuine sign stay+recenter, eight flips, physical growth
word 001010000, exponent rank gain one, the middle amplitude preserved,
and every state nonpalindromic. Outer coefficients do NOT return.
There is no infinite-recursion claim.
