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

## Subject placement candidate

The accepted isolated module remains `P196Research70.CanonicalIntervalValue`. The earlier inactive placement packet is permanently preserved at `e57e2681dcc6b703f5907e95185ab935f1e0e6fb`. This separate candidate proposes `P196.DigitCarry.CanonicalIntervalValue`, at `lean/P196/DigitCarry/CanonicalIntervalValue.lean`, with the historical theorem namespace 和 registry project key unchanged.

The actual subject migration maps the two imports as follows:

| Original module token | Candidate module token |
| --- | --- |
| `P196.Foundations.IncomingCarry` | `P196.DigitCarry.IncomingCarry` |
| `P196.Agent104P620Witness.PalindromeBridge` | `P196.Prefixes.Decimal196.Prefix739.PalindromeBridge` |

These are the only two source changes. Every subsequent byte, including theorem statements, proofs, namespace, original comments, 和 axiom-print commands, is preserved. Position-aware inverse substitution restores the exact accepted source hash. Both dependency source files remain byte-identical at their relocated paths, 和 `P196.Foundations.LychrelDigitSums` retains its path. The inherited source comment records the earlier pre-verification checkpoint; the original receipt above supplies the original acceptance status.

The concrete migration manifest has SHA256 `df7a31326378c6fc507ca9e8ff4d2cc761134441591c0efd953945cd1f656f47`, Git blob `7d918bdece8a048bd94c950dd2c32d79679d2a0d`, at owner106's local commit `59258099e2b06b4dd108304cfe27e1677454edf7`. The same bytes were observed staged in owner105's combined worktree. GitHub lookup for that local commit returned404 during this review; no remote publication is inferred. The manifest itself labels compilation, kernel replay, 和 axioms pending. `DigitCarry` placement is a proposed classification for this new inactive module, using the actual subject guide 和 combined-worktree AGENTS; the migration manifest has no entry for this new module.

**Canonical integration verification remains pending.** The original object belongs to the original isolated module. The new module 和 renamed dependency identities need their own valid canonical compilation, same-object replay, 和 imported endpoint audit evidence. The existing owner must reconcile the migration, apply the four-file packet, regenerate the existing catalog, 和 complete the standard maintenance gates. A changed-only report is sufficient only after the migration's verification-input changes have their required full gate; otherwise the combined change requires full verification. No Lake, verifier, toolchain, or policy changes are included in this candidate.

The complete source mapping 和 original acceptance record are in [integration-origin.json](../../reports/digit-carry/canonical-interval-value/integration-origin.json). The global target remains `Lychrel196.Decimal196Conjecture`, requiring absence of a palindrome at EVERY natural-number iterate of196. These two transport lemmas neither prove nor disprove that statement.
