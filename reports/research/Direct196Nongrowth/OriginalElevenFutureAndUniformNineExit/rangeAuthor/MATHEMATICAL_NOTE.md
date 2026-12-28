# U15 / U3 = 11: current-column reflected-carry bound

Status: SOURCE_ONLY_UNCOMPILED. One author source/certificate comparison passed523 checks 和12 findings. No independent review or native admission is claimed.

The Foundation-only full15 theorem proves `4 ≤ u i ∧ u i ≤ 11` from two SAME nongrowing current-column maps, lower carries `(1,0,0)`, 和 reflected alternatives `(0,1,free)` or `(1,0,0)`. The original incoming bound `1 ≤ U4 ≤ 12` is unnecessary.

Let `x=u i`, `y=v i`, `z=r i`, `a=carry u (L-(i+1))`, `b=carry v (L-(i+1))`, 和 `c=carry r (L-(i+1))`. All following bits stay within their actual physical bounds.

In the reflected `(0,1,free)` branch, the reflected windows give `x+a≤9` 和 `10≤y+b`. Thus `x≤9`, `y≥9`; the U balance then forces `x≥4`. The theorem retains both exact balances. If `x=9`, it derives `y=z=9`, outgoing lower `(1,0,0)`, following U/V reflected bits `(0,1)`, 和 equality between the current/following R reflected bits. Neither R bit is assigned.

In the reflected `(1,0,0)` branch, the U window gives `x≥9` 和 outgoing U lower1. The V/R reflected-zero windows give `y,z≤9` 和 outgoing V/R lower0. The V balance is `z=2*y+b`, hence `y≤4`. The U balance is `y+20=2*x+1+a`, hence `x≤11`. The entire correlated result is retained, including `z+c≤9`.

At the original index4, FifteenContinuation provides lower U/R `(1,0)`. The U3=11 FourthCases arm supplies lower V0. Its existing G3 relation, combined with Root's G3≥16, gives precisely the two reflected alternatives. The only room condition is `4<L`; no next-column map or future guard enters this lemma.

The three physical helper declarations are literal copies from4d074, whose549/16 peer is reused. Five new small Nat lemmas plus two public-branch contracts are checked using33 affine/rounding derivations for43 goal clauses. The full15 applied audit 和 all64 helper-call operands are checked. Ordinary Lean source remains uncompiled.
