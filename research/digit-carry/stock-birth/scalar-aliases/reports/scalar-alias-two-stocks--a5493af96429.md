# Two-stock scalar alias and centered relative charge

Two exact original folded-carry results in Lean 4.19.0, independently replayed in strict mode and by the official kernel checker. These are finite structural results, **not a Lychrel existence proof**.

## Cross-width coalescence

For all natural (u,v), `ScalarAliasTwoStocks.coalesces` certifies genuine original `CompleteStep` paths from both

- flat source: ([1],2^{u+1},[0,18],16^{v+1}), real center 16;
- growth source: (11^{u+2},[9],7^{v+2}), real even width (no center),

to ([2],4^{u+1},[1,17],14^{v+1}), real center 14. The superscripts denote repetitions of folded raw coefficients, not decimal integers.

## Gauge collapse and scalar-relative charge

`ScalarCenterRelativeCharge` proves the exact original-`Walk` G-collapse of an arbitrary mixed strict gauge tape (q_i=s) or (s+9), with valid physical ports and matching real terminal center. The complete centered packet relative to a uniform scalar baseline transports its charge by doubling modulo 18 under F or G, provided the old cut is the specified matched scalar cut (G additionally uses the true scalar delay). For the center packet ([1,17],14^v) with center 14 relative to scalar 4, the initial charge is (30+20v); vanishing modulo 18 forces (vequiv3pmod9).

The matched-cut hypothesis is essential; no claim is made that the actual cut persists indefinitely. The all-parameter cross-width family does not by itself recurse: some finite instances subsequently reach palindromes.

## Replay

Both modules import the original-compatible [SingletonRelay](../centered-stock-relay/SingletonRelay.lean) checkpoint (exact blob `094db366945652bf40a87d6d6115d0d86435de61`); its multiwall providers are identified in the [dependency manifest](../multiwall-variable-recharge/manifest.json). Use Lean 4.19.0 with that verified provider directory on `LEAN_PATH`. No `sorry`, `admit`, `native_decide`, or nonstandard axioms are introduced.
