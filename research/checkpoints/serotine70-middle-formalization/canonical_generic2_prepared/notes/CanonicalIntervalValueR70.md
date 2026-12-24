# Canonical interval digit 和 value transport

## Original theorem acceptance

The two endpoints below passed strict Lean4.19 compilation, official replay of the SAME emitted object, 和 a separate imported axiom audit in [run51661571083](https://github.com/taco-jpg/p196-algorithm/actions/runs/51661571083), job159691835979, at source execution commit `dc53c700088e861fd5e5075306cfb2ef75238595`. All3 native stages exited0. Both exact imported axiom lists are `[propext, Quot.sound]`.

[Permanent original evidence](https://github.com/taco-jpg/p196-algorithm/tree/3ddd955e8ec55e725e5f69afe601b3005bdc4186/research/checkpoints/serotine70-middle-formalization/generic_verified_51661571083) preserves the complete source, original receipt,3 logs, emitted object, dependency provenance, runtime identity, 和 independent review. Source SHA256 is `cac15f777d7c4114cefb286a12b9e7af8d3f4675efeb003eaf20b35a072c4b19`. Original object SHA256 is `5b13f81dd933876f40fc31fa852fba86eeaea38e9f6362e7da766bb5b2fca2f3`; receipt SHA256 is `30efcb4462a51a6de6e71b22421332ea3dd0e93999d050fdd806de431c3bf8d6`.

## Exact scope

Both endpoints retain a full canonical source `n` represented by `e` at width `L`, the SAME full canonical successor `step n` represented by `d` at width `L`, the original full coefficient word `columnSum e L`, interval bound `k + c <= L`, full terminal carry0, 和 left interval carry0.

| Endpoint in `P196Research70.CanonicalIntervalValue` | Additional hypothesis | Conclusion |
| --- | --- | --- |
| `canonical_interval_digit_join` | None | For every `i < c`, `d (k+i)` equals the zero-inlet output at `i` of the original source coefficient interval. |
| `canonical_interval_value_join` | The SAME full computation has right interval carry0 at `k+c`. | The width-`c` value of the actual successor interval equals the width-`c` value of the original coefficient interval. |

The interval keeps its original width, including leading zeroes 和 `c = 0`. The proof composes existing full-successor canonical uniqueness, arbitrary-interval carry transport, 和 the existing value/output identity. It introduces no canonical middle number or ordinary reverse-add operation on a detached middle. Original helper results retain their earlier authorship. The intended consumers are researcher13's SAME actual predecessor/middle contracts; those consumer modules are outside this two-endpoint integration packet.

## Canonical placement

The original accepted isolated module is `P196Research70.CanonicalIntervalValue`. The proposed active module is `P196.Research70.CanonicalIntervalValue`, at `lean/P196/Research70/CanonicalIntervalValue.lean`. Its entire source is byte-identical; theorem namespace, statements, proof bodies, direct imports, 和 the original source comment are preserved. The original comment records its pre-verification checkpoint state; the dated actual receipt above establishes the original scoped acceptance.

This placement is required because the existing Lake library uses `P196.+` 和 the canonical verifier enumerates `lean/P196`. It changes no Lake, compiler, verifier, or axiom-policy setting. The registry fragment registers only these2 original theorem names. No existing active source is removed or renamed.

**Canonical integration verification remains pending.** The original isolated receipt establishes the original module's acceptance; it does not establish a new canonical-module build or whole-project success. The existing main integration owner must apply the packet at a reconciled base, regenerate the canonical catalog, run the required maintenance checks, 和 run the unchanged canonical changed-source verifier. That new report must identify its exact source/module identity 和 retain its changed-only scope. The original object cannot be relabeled as a fresh canonical verification receipt.

The source-origin mapping is in [integration-origin.json](../reports/research/CanonicalIntervalValueR70/integration-origin.json). The global target remains `Lychrel196.Decimal196Conjecture`, requiring absence of a palindrome at EVERY natural-number iterate of196. These2 transport lemmas neither prove nor disprove that statement.
