# Periodic derivative same-component join

**Scope:** exact finite unequal-age common-future construction, not recurrence or a Lychrel witness. Kernel-checked original decimal Lean for every natural `k`, `r=k+2`, and every `1 <= d <= 8`.

Put (Z=10^6), (R_r(Z)=\sum_{i=0}^{r-1}Z^i), (m=6r-1), (S=110R_r(Z)). Define

- (A=990R_{2r}(1000)=(990)^{2r}) (literal decimal concatenation, width (6r)).
- (A_1=f(A)=1089R_{2r}(1000)), width (6r+1).
- (D_d=11d(10^m-1)+99S), width (6r+1).
- (F=99(10^m+91S)), width (6r+2).
- (P=\mathrm{189}(\mathrm{099})^{2r-2}\mathrm{0981}), a literal palindrome of width (6r+1), and (A_P=10P) of width (6r+2).

The exact original identities are
[
f(A)=A_1,\quad f(A_1)=F=f(D_d),\quad f(A_P)=f(F).
]
The five vertices (A,A_1,D_d,F,A_P) are not palindromes. Therefore all belong to the actual undirected safe component rooted at (A), with original `SafeComponent.Connected` edges. This does not connect different parameters (r).

The Lean proof uses ordinary decimal blocks in low-first order, a geometric-repeat identity, literal full-width reversal via `actual_reverse`, and arithmetic balances. No alternate reverse or palindrome definition is used. The exact source blob `23128cd772e5c27f9450513661cff9bb15f873e3` independently passed strict Lean 4.19.0 and official lean4checker; all eight printed theorem endpoints use only standard Lean axioms.

## Finite independent replay

`check.js` additionally confirms the same identities by BigInt literal reversal at 864 representative members of the more general separated two-run mask construction (including the unformalized (r=1) example and varied odd outer guards/even gaps). It checks the periodic Pal1 alias independently for (1\le r\le 80). These tests are not substitutes for the Lean proof or evidence of recurrence.

Dependencies: the repository's `DerivativeAmplitudeReset` and `P196.Foundations.SafeComponent` modules; use the same strict checkpoint import paths as the original verified build.
