# OriginalFirstHit110 source review

Status: complete inactive proof source; not compiled, kernel-replayed, or endpoint-audited. No native gate was run.

## Source identity

- Source: `research/checkpoints/serotine8-nongrowth-20261224/draft/OriginalFirstHit110.lean.txt`
- SHA256: `f8153271f1bcef4c2b9e5df39009be6ecde65b422cd7d1fdc043bbbc991b56ba`
- Bytes: 3554
- Endpoint: `Direct196Nongrowth.one_entry_overflow_iff_original`
- Sole import: `P196.Direct196Nongrowth.OriginalSourceCanonical`.
- Its actual transitive closure contains 54 existing P196 modules, all source hashes matching the frozen Gate25 67-module inventory. Zero old dependency additions. The inventory's historical pre-acceptance labels were not changed; parent reports Gate25 accepted.
- Existing canonical bridge `SevenColumnKernel.PalindromeBridge.canonical_unique` is absent from this closure. The proof therefore consumes the already imported `DecimalQuantitativeMass.decimalLength_of_canonical` and `DecimalDigits.value_injective` directly. It introduces no replacement uniqueness theorem or extra dependency.

## Statement 和 clock review

The premises are precisely: `2 <= t`; canonical `h,U` at actual `orbit 196 (t-2)`; canonical `g,W` at actual `orbit 196 (t-1)`; actual carry of `g,W` equal to one; palindrome at actual `t+1`. The conclusion is

```lean
carry (columnSum h U) U = 1 ↔ Original110Grammar (columnSum h U) U
```

No first-hit minimality, extra width bound, independently realized word, or preceding-overflow premise is added. The earlier carry being one is the left side of the iff; the preceding-zero alternative remains possible.

The forward proof obtains the physical successor through accepted `iterPairs_representation` at one step. Its width becomes `U+1` only after introducing the left-side carry hypothesis. Arithmetic establishes `(t-2)+1=t-1`; equality of canonical decimal lengths derives `U+1=W`. Fixed-width value injectivity identifies every in-range digit with the supplied `g`, including each reflected digit. Equality of all physical column sums then transports the given carry through `carry_congr_upto`.

The accepted exact grammar iff is applied at clock `t-2`, with the full representation `q := columnSum h U` discharged by reflexivity. The target is rewritten using `(t-2)+3=t+1`. The reverse proof is its first-carry projection.

## Static checks

The unchanged saved `tools/lean_source.py` parser found one import, no banned proof tokens, and no metaprogramming bypass tokens. There is exactly one theorem declaration and its corresponding `#print axioms` command. Imported source hashes were checked without compiling or replaying any dependency. Lean elaboration remains the required next verification gate owned by root.
