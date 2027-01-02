# Unequal-width separated block common-future aliases

All statements here use the ordinary unpadded decimal reversal. Let
[
F(A,B;v,m)=A(10^u+1)+B10^v(10^m-1),
qquad u=2v+m+d-h,
]
where (h=operatorname{digits}(A)), (d=operatorname{digits}(B-1)), and the stated bounds keep all blocks disjoint. Put (B^*=10^d-operatorname{rev}_d(B-1)), with (operatorname{rev}_d) meaning reversal of a padded (d)-digit block, and (A^*=operatorname{rev}(A)).

The literal MSB-first word is
[
A;0^{v-h};(B-1);9^{m-d};(10^d-B);0^{v-h};A,
]
with both central cap blocks padded to (d) digits, and the outside cap (A) of true width (h). It has true width (u+h). The two gaps have equal lengths. Reversing the central block sends (B(10^m-1)) to (B^*(10^m-1)) because the low cap is the (d)-digit complement of (B-1). Reversal of the entire word therefore replaces (A,B) by (A^*,B^*) with their **original block widths retained**, even if a reversed cap has leading zeros. The *numeric* map is
[
f(F(A,B;v,m))=(A+A^*)(10^u+1)+(B+B^*)10^v(10^m-1).
]

## Alias 1
For (v,mge5), take (u=2v+m+1).

| source cap (A) | central (B) | (A^*) | (B^*) | actual width |
|---:|---:|---:|---:|---:|
| 29 | 302 | 92 | 897 | (u+2) |
| 110 | 1100 | 11 | 99 | (u+3) |

Both actual sources have the identical numeric successor (121(10^u+1)+1199W), (W=10^v(10^m-1)). One gains a digit, the other does not. For the first source the reversal is larger; for the second source it is smaller. The common successor is also nonpalindromic: its cap (121) is symmetric but its central coefficient (1199) reverses to (1089), at the same aligned position. The difference is (110W>0).

## Alias 2 and exact palindrome-quotient repick
For (v,mge6), take (u=2v+m+2).

| source cap (A) | central (B) | (A^*) | (B^*) | actual width |
|---:|---:|---:|---:|---:|
| 29 | 3212 | 92 | 8877 | (u+2) |
| 110 | 10090 | 11 | 1999 | (u+3) |
| 110 | 10990 | 11 | 1099 | (u+3) |

Their identical numeric successor is (121(10^u+1)+12089W). The third source is literally (10P), where
[
P=11(10^u+1)+1099 W
]
is a palindrome: (1098+operatorname{rev}(1098)=9999), so the central block of (P) is symmetric within its physical width. The first source differs from its reverse in the increasing direction, the second and third in the decreasing direction. The common successor is not palindromic, since (12089^*=11979) and the same aligned central block differs by (110W). Each actual source has residue (4mod9) and the common successor residue (8mod9).

The common-future equalities and nonpalindromicity of all endpoints are proved over arbitrary indicated (v,m) in `lean/P196/Foundations/AdjacentBlockAlias.lean` (exact verified blob 23294616ae33579499db8a1ad0d155be0272b966, Lean 4.19.0 warnings-as-errors and independent official lean4checker; all six printed endpoints use only propext and Quot.sound). The separate literal checker `adjacent-block-alias.js` checks 252 first and 285 stronger pairs, including their true widths and ordinary digit reversal.

These are genuine safe unequal-width edges, not a forward recurrence. Variables (u,v,m) are unchanged by each displayed alias. No repeatedly increasing component or decimal Lychrel seed is established.
