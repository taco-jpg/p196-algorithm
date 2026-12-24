# K1WindowRetention technical API preflight

Status: **SOURCE-ONLY PREFLIGHT; TARGETS UNCOMPILED**. No Lean, Lake, native checker, imported audit, or remote action was executed. The original three sources were not edited. Researcher88 retains mathematical ownership; researcher75 retains the sole compilation/repair/replay/audit route. This review is shared with `/root/hosted_gate` for its separate future gate preparation.

## Exact intake

| Target | Bytes | SHA-256 | Selected endpoints |
| --- | ---: | --- | ---: |
| `P196.K1WindowRetention.Scans` | 5658 | `49968977cb9a0cf1d771ceb1940e81ab640c1520b39a419945e2996456b4388d` | 4 |
| `P196.K1WindowRetention.Step` | 9282 | `ac81970abf7f6b3601272e7dff67a8a19d5068923879164983d59b9d7284c887` | 5 |
| `P196.K1WindowRetention.Horizon` | 7255 | `2d1e6939a0db6dd975f671e35b12c90dfac78fa22916b377768d5efd0f777ce8` | 3 |

The local files match the parent handoff exactly. The existing independent mathematical source review is retained as authoritative input: `SOURCE_REVIEW.md`, 9735 bytes, SHA-256 `3aa20d7ab6a4354038c464a8cd2ba39acf31be0b2f9a0a474bc000bc69125882`. No mathematical proof from that review was duplicated.

## Imports 和 accepted dependencies

`Scans` directly imports `P196.K1MaskNormalization.Norm`. `Step` directly imports `Scans` 和 `P196.K1MaskNormalization.PairSum`. `Horizon` directly imports `Step`.

The entire project dependency closure below these new targets is exactly `Norm`, `ClearBit`, 和 `PairSum`. Their source hashes were checked against the accepted pins supplied by the handoff/current root evidence. `Bounds`, `Word64`, 和 `PairSumWord64` are excluded; none is needed by a source reference here.

| Accepted dependency | Source SHA-256 | Accepted object SHA-256 from existing receipt |
| --- | --- | --- |
| `Norm` | `befc00439816df4c99b1746717caa0704ea0063312b7c3fd5221eff188c5f025` | `c5fe9415c8252fca26554f52ff37e76d9c5eb5c1394a862aa8906b2bbb501e55` |
| `ClearBit` | `1d95d8fc8cf3f332e00e12e5912f2a3f60a9ef70db79ea77fb0751da8916e04c` | `beab9ea32d25ba0cda27c91d06a76f7cf01bb9b53d673e5396516e0dc906ebed` |
| `PairSum` | `058e7e022d132e55f5f9dde63b8fc82e0d83679de20148ed5ca94b892feec479` | `d6a96c9725beb552413f0124cd746c497ac1af2f3937e32e7899b20947a3cea9` |

These are existing dependency identities, not fresh execution receipts from this preflight. Norm's historical successful compile omitted `warningAsError`; its original replay 和 imported audit remain the accepted evidence. A new strict-compile receipt must not be invented for that prior stage.

## Consumer interface findings

### Normalization calls in Scans

The accepted `P196.K1MaskNormalization.norm_sound` takes precisely:

```lean
{b p cm x c : Nat}
(hb : 2 ≤ b) (hx : x ≤ 2 * b - 2) (hc : c ≤ 1)
(hp : p.testBit x = true) (hcm : cm.testBit c = true)
```

Its conclusions are membership at `(x + c) % b` in `normDigits b p cm` 和 at `(x + c) / b` in `normCarry b p cm`. `normDigits_sound` has the same inputs 和 the digit projection. The `upCarry_retains` 和 `upDigit_retains` calls supply these arguments in the correct order, with coefficient/carry masks inferred from their exact memberships.

The consumer's `Has` is an abbreviation for `Nat.testBit ... = true`, so no conversion theorem or extra import is needed. The scalar carry bound uses the actual Lean4.19 interface `Nat.div_lt_iff_lt_mul (Hk : 0 < k) : x / k < y ↔ x < y * k`.

### PairSum call in Step

The accepted `P196.K1MaskNormalization.PairSum.pairSum_sound` takes:

```lean
{a z x y : Nat} (hx : has a x) (hy : has z y)
```

It returns `has (pairSum a z) (x + y)`. `possible_retains` supplies the two original selected-source memberships from `selected_sources_retain`. The imported lowercase `has` 和 local uppercase `Has` reduce to the same bit-test equality. `possible` 和 `nextValue` unfold to those same two mask/scalar selections. No word-width theorem or new support-bound assumption is needed for this Nat membership statement.

### Local interfaces in Horizon

`frame E t` has width definitionally equal to `window E`. Thus the `Represents` hypotheses passed to `oneStep_retains` 和 returned by the induction have the required width. The source shifts both `hlegal` 和 `hstep` to time `t + 1`; the induction conclusion remains `X (t + H)`.

The exact core lemma `Nat.testBit_two_pow_sub_one (n i : Nat)` exists with result `testBit (2^n - 1) i = decide (i < n)`, matching `fullMask_retains`. No missing Mathlib lemma was identified.

## Strict compilation preflight result

No definite unknown-constant, namespace, imported-type, or additional-project-dependency mismatch was identified. All twelve selected declarations 和 axiom-print requests were found under the expected namespace. Static inspection found no proof holes, custom axiom declaration, native-decide shortcut, unsafe declaration, or metaprogramming bypass in the supplied sources.

This is not a strict compiler result. Definitional reduction in `apply`/`exact`, tactic simplification, induction elaboration, warning production, resource use, 和 generated obligations remain subject to the sole owner's actual compiler run. In particular, the local `simp only` blocks 和 the `run_retains` induction were inspected as source, not executed. No speculative source repair was made.

The mathematical qualifications already recorded by review `3aa20d7a` remain unchanged: the SAME concrete continuation supplies all step, lattice, carry, growth, prefix, 和 parity hypotheses; table instantiation, physical-word extraction, whole-program word correspondence, DFS/offset exhaustion, 和 original196 entry are separate obligations. These qualifications are part of the scope boundary, not newly discovered gaps in the conditional statements.

## Exact endpoint/type artifact

`endpoint_inventory.json` contains direct imports, module ownership, all twelve fully qualified endpoint names, exact source binders/conclusions, 和 the three accepted dependency pins. `K1WindowRetentionTypeAudit.lean.txt` encodes the twelve copied contracts as fully qualified, explicitly annotated `#check` commands. It introduces no theorem or definition 和 is itself uncompiled.

`source_intake.json` binds this record to the exact handoff 和 prior source-review hashes. All evidence here remains separate from future target acceptance 和 canonical repository activation.
