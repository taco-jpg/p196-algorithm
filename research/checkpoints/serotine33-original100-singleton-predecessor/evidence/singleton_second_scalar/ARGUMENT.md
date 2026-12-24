# Singleton second-successor endpoint consequences

Status: source-only proof draft. No Lean compilation, kernel replay, imported-axiom audit, numerical search, or enumeration has been launched for this module. The exact source dependency is pending `RunCompletion.lean`, SHA256 `407780cda675065dba226113854893c7a89a512b8921ba98073ea78a262bdc84`.

The Lean source is `work/lean/P196/Direct196History100/SingletonSecondScalar.lean`, in namespace `Direct196History100`.

## Exact zero-interior interpretation

The existing definition `LocalLongRunSmall u v alpha beta 0` retains endpoint values

\[
U=\operatorname{runEndpoint}(u,v),\qquad
V=\operatorname{runEndpoint}(v,u)
\]

和 the exact two inequalities

\[
\operatorname{image}\left(U,\alpha,\left\lfloor(V+\beta)/10\right\rfloor\right)\le 9,
\qquad
\operatorname{image}\left(V,\left\lfloor(U+\alpha)/10\right\rfloor,\beta\right)\le 9.
\]

The strict-interior quantifier is empty. The transfer `repeatCarry I 0 c` is definitionally the accepted `IncomingCarry.carryIn` base case, namely `c`. The new `local_singleton_small_iff` only exposes this reduction; it does not replace an inlet with an independent choice.

## Fourteen flank

Assume `v ≤ 18`, `v ≠ 9`, `alpha ≤ 1`, `beta ≤ 1`.

If `v ≤ 8`, then `U=4`, `V=10+v`, 和 `(V+beta)/10=1`. The left endpoint image is therefore `9+alpha`. Its smallness implies `alpha=0`.

If `v ≥ 10`, then `U=5`, `V=v-9`, 和 `(V+beta)/10 ≤ 1`. Both emitted digits at the left endpoint are at least five, so the smallness premise is impossible.

Thus `singleton_fourteen_inlet_zero` proves

\[
\operatorname{LocalLongRunSmall}(14,v,\alpha,\beta,0)\ \Longrightarrow\ \alpha=0.
\]

## Eighteen flank with zero inlet

Assume `v ≤ 18`, `v ≠ 9`, `beta ≤ 1`, with the left exterior inlet fixed to zero.

If `v ≤ 8`, then `U=8`, `V=10+v`, 和 `(V+beta)/10=1`. The left endpoint image is seventeen, contradicting smallness.

If `v ≥ 10`, then `U=9` 和 `V=v-9 ≤ 9`. The left endpoint image can be small only if `(V+beta)/10=1`. Since `v ≤ 18` 和 `beta ≤ 1`, this forces exactly `v=18`, `beta=1`.

Thus `singleton_eighteen_zero_inlet` proves

\[
\operatorname{LocalLongRunSmall}(18,v,0,\beta,0)
\ \Longrightarrow\ (v=18\ \land\ \beta=1).
\]

Both consequences use the left endpoint inequality after the exact zero-interior reduction. The Lean proofs split only at the nonnine threshold `v ≤ 8` / `v ≥ 10`, normalize the existing endpoint definitions, 和 discharge bounded linear/modular arithmetic with `omega`. No positive-interior classification is reproved.

## Verification obligations

The source contains full proof bodies 和 endpoint `#print axioms` commands. No placeholders are intentionally introduced. The pending dependency must pass its own gates before this source can be accepted. This draft still requires genuine Lean elaboration, kernel replay, 和 imported-axiom audit; no successful verification evidence is claimed here.
