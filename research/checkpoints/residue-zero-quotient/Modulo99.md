# Multiples of ninety-nine

The invariant sector extends the residue-zero quotient formula. Let (n=99m) have true decimal width (Lge2). Put (W=L-2), write the quotient using (W) lower digits followed by its top digit (e) and a zero, all least significant first. The lag-two subtraction (100m-m) generates ordinary decimal digits using outgoing borrows

[
\beta_{i+1}=[m_i+\beta_i>m_{i-2}],\qquad \beta_0=0,
]

with missing lower digits zero. The width bound forces \(\beta_L=e\). Denote the reversed lower quotient by (R) and reversed outgoing borrow digits except the last by (B). Then

[
\operatorname{rev}_L(n)=99(B-R),\qquad
m'=m-R+B.
]

Thus this invariant sector has a **binary decimal borrow word** (B), instead of the (11B+e) correction in the divide-by-nine formula. A palindrome satisfies (m+R=B). The last borrow cancels the reversal contribution of the top quotient digit exactly.

The independent Lean 4.19 and official kernel replay checked the arithmetic identity, generated borrow theorem, and digit range with only standard axioms. This is not a claimed Lychrel existence proof.
