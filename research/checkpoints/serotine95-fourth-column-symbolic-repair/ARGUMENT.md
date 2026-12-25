# Symbolic repair of the original fourth-column classifier

Status: **complete Lean source; independent source/API review 和 native acceptance pending.**

The original first compile reached its 1200-second limit without an object. This checkpoint replaces the closed Fin19 × Fin512 reduction with symbolic reasoning. It preserves every original definition, original option, the complete public `candidate_support` declaration/proof tail, 和 the original expanded imported audit.

## Same candidate, same rows

The proof eliminates the original Option binds in sequence. Each `withPrefix` result is proved equal to its supplied step output before the next edge is consumed. It therefore retains the same nine states, nine `cut code k` values, 和 returned sixth-row fourth coefficient. The original terminal four-coordinate condition remains in the hypothesis; the final arithmetic needs only its third 和 fourth bounds.

The emitted fourth coordinate is always the sum of two decimal residues, hence at most18. Each `cut` is at most1. Six small transition lemmas extract exactly:
```text
x0+b0<10; x1=2*x0+b0
x2=(x1+1)%10+8+(x1+b1)/10
10<=x2+b2; x3=(x2+1)%10+(x2+b2)%10
x4=(x3+1)%10+6+(x3+b3)/10
10<=x4+b4; x5=(x4+1)%10+(x4+b4)%10
10<=x5+b5; x6=x5%10+(x5+b5)%10
```

The existing `OuterElevenNineSixRecurrenceSupport.six_recurrence_support` at959468b4 is then applied once. Its full type gives the original initial support 和 `x6≤9`. Its proof is reused as a dependency, with native status still separate.

## Three-edge tail

Write `u=x6`. The `u=9` branch immediately satisfies the required support.

For `u≤8`, the real high-cut quotient `(u+b6)/10` is0. The growth transition gives
`q7=(2,1,9,u+10)`.
At the next nongrowth edge, `(u+10+b7)/10=1`, hence
`q8=(4,3,9,2*u+b7)`.

Let `v=2*u+b7`. The SAME final nongrowth step gives:
```text
q9.c = 9 + (9 + (v+b8)/10)%10
q9.d = v%10 + (v+b8)%10
```

The terminal third bound forces the quotient to be nonzero, so `10≤v+b8`. With the two bit bounds, this implies `u≥4`. If `v=9`, then `u=4`. Otherwise `10≤v<20` 和 `10≤v+b8<20`; the terminal fourth bound then yields `u≤7`. Thus `u∈{4,5,6,7}` in this branch, giving the required union with9.

The decisive `terminal_tail_support` has only3 Nat parameters 和5 premises. No `omega` call occurs in the complete nine-row composition. The scalar recurrences 和 tail are joined by exact theorem applications.

## Physical statement

The original physical consumer at4a1a737a is retained byte-for-byte, including its original width3 premise, derived physical width4, actual nine carries, seven supplied heads, initial third alternatives, entire terminal row bound, 和 exact SAME row-six fourth coordinate. It continues to call the unchanged public `candidate_support` API. No second physical reconstruction or weaker public premise was introduced.

No finite candidate or inverse evaluation, accepted-proof rerun, payload download, native process, ref or active workflow change occurred. All new source remains excluded. The source contains no sorry, admit, new axiom, native_decide, or closed finite decide+kernel proof. Actual compile/replay/imported-audit receipts remain pending.
