# Exact alternating interface charge at a growth-ended palindrome role

This is an analytic interface condition for the [56-clock centered period-three body](README.md) and an arbitrary finite nonstationary actual exterior. It does not assume a fixed cap width, provide a compatible cap, or prove nonpalindromicity.

Fix an ordinary spatial cut index (i\ge0) measured from the actual outer end. Let (q_i,l_i,h_i) be the actual raw column and low/high carry at cut (i), so its emitted digits are (u_i=q_i+l_i-10l_{i+1}), (v_i=q_i+h_{i+1}-10h_i). Let superscript (b) denote the periodic body extended across all integer indices, including the missing fictitious column (-1). Suppose actual and body columns and ports coincide beyond a finite front. Define finite defect polynomials
[
Q(z)=\sum_{i\ge0}(q_i-q_i^b)z^i,\quad
L(z)=\sum_{i\ge0}(l_i-l_i^b)z^i,\quad
H(z)=\sum_{i\ge0}(h_i-h_i^b)z^i.
]
Write (\Delta l_0=l_0-l_0^b=-l_0^b), (\Delta h_0=h_0-h_0^b=g-h_0^b).

At a flat clock, actual and body output (q'_i=u_i+v_i). Direct shift accounting gives
[
zQ'=2zQ+(z-10)L+(1-10z)H+10\Delta l_0-\Delta h_0.
]
At growth, actual output head (q'_0=u_0+1), other columns (q'_i=u_i+v_{i-1}); the body uses (v^b_{-1}) in place of the actual leading1. Thus
[
Q'=(1+z)Q+(1-10/z)L+(1-10z)H
 +10\Delta l_0/z-\Delta h_0+(1-v^b_{-1}).
]
These are Laurent expressions with cancellation of all negative powers. They concern the ordinary columns up to the common pure tail; the true terminal is separately guaranteed by the centered body when it is reached before the physical center.

## Palindrome quotient debt

For an actual trailing-zero palindrome alias at a role, integrate (q'_i=p'_i+p'_{i-1}), (p'_{-1}=0). The body integrates with (p^{b\prime}_{-1}) fixed by its absolute phase. Once the raw defect has ended, the integrated difference alternates with coefficient
[
\delta'=Q'(-1)+p^{b\prime}_{-1}.
]
The formula follows by summing the recurrence (\Delta p_i=\Delta q_i-\Delta p_{i-1}) with signs ((-1)^i), including (\Delta p_{-1}=-p^{b\prime}_{-1}).

At each of the 24 growth phases of the exact body, the two outgoing carries at each raw column agree, (l^b_{i+1}=h^b_i) (read directly from the published (L,H) arrays, where the checker stores (H_i=h_{i+1})). In particular the next palindrome digit is
[
p^{b\prime}_i=v_i^b+l^b_{i+1}-h^b_{i+1}.
]
Indeed the sum of two adjacent candidates differs from the exact emitted (q^{b\prime}_i) by (11(l^b_{i+1}-h^b_i)=0); uniqueness of odd-period integration proves equality with the displayed p motif. At the preceding column (-1),
(p^{b\prime}_{-1}=v^b_{-1}+l^b_0-h^b_0).

Evaluating the exact growth transfer at (-1) now gives
[
\boxed{\delta'=11\bigl(L(-1)+H(-1)+l^b_0\bigr)}.
]
If there is even one ordinary cell of the pure body after the defect and a genuine palindrome alias, both integrated digits are in (0,\ldots,9); hence (|\delta'|\le9). The boxed integer multiple of11 is therefore zero. The necessary interface equation is
[
\boxed{L(-1)+H(-1)=-l^b_0.}
]

Thus a growth-ended palindrome role cannot carry nonzero alternating palindrome-digit debt into this pure body, even with a variable-width exterior. This is a constraint on any prospective moving front, not a constructive recurrence or a proof excluding every front. The local matched-outgoing carry property of growth-ended palindrome aliases is consistent with the stronger columnwise carry condition already used in the other palindrome-role lanes.
