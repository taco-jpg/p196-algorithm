# Exact alternating charge of original folded walks

This checkpoint proves full integer identities (not merely a numerical congruence) for arbitrary original `Walk` segments. They give a local-to-global charge test on anti-reflected intervals with opposite carry ports. No persistent protected interval or Lychrel existence is asserted.

For a raw ordinary word (q_0,dots,q_{m-1}), write (D=sum_{i<m}(-1)^i(q_i-9)). For an original port (s), define
`fDebt(s)=low+high-1`, `gDebt(s)=delay.toNat+low-high+1`.

The exact original F and G walk identities are

```
F: D' - 2D = fDebt(start) - (-1)^m fDebt(end) + 11k
G: D'      = gDebt(start) - (-1)^m gDebt(end) + 11k
```

for some integer (k). No approximation of physical carries or terminal states is made.

Consequences:

- With both source cut ports opposite (low+high=1), an F walk multiplies D modulo 11 by 2, and preserves a nonzero charge.
- A G walk with start debt in 1..10 and end debt 0 or 11 creates nonzero charge, independent of interior contents.
- At an actual G cut immediately after a strict raw coefficient q other than 9, opposite outgoing carries imply the start debt is in 1..10. After q=9 an opposite cut has debt 0 or 11.
- Nonzero alternating deviation gives a real raw coefficient other than 9. If such a coefficient belongs to a genuine anti-reflected pair summing to 18, at least one mate is high, so this supplies a local F nonpal witness.

## Verification

Exact source blob `fdeb260272a53cd3d47f21a0f0b41f6e4a99a801`. Native and independent root strict Lean 4.19 replay PASS10; official lean4checker v4.19.0 exit 0. Only `propext`, `Classical.choice`, `Quot.sound`. Imported original physical walk module `SingletonRelay` ([source](../centered-stock-relay/SingletonRelay.lean)) and its existing [exact dependency manifest](../multiwall-variable-recharge/manifest.json), unchanged.

The application to a real indefinitely growing anti-reflected block remains open. No checker or original arithmetic semantics are changed.
