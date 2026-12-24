# Fixed sixteen-column control: independent source review

Status: SOURCE REVIEW PASS WITH ONE POSSIBLE STRICT-LINT WARNING. This review is not Lean compilation, kernel replay, imported-axiom audit, or a new numerical experiment. No compiler, checker, trajectory script, search, or census was launched by this reviewer.

## Exact reviewed inputs

- Lean source: `work/lean/P196/Direct196History100/RunGuardControl.lean`
- Lean source SHA256: `aee9b31fa8b0330858d4895cfe3778428d4e4b6b4f9549c757f415ad7c2f8029`
- Fixed numerical record: `work/run_guard_control/control_trace_second.json`
- Numerical record SHA256: `96a88b2a4a3b0c18109ea3a86c9d48a6322d91ed2a99ee36fcc72e0331386b7b`
- Record-producing script, inspected only: `work/run_guard_control/check_control_second.py`
- Script SHA256: `e1d9d518bfa6f6f383fbed2718b97df557712a48937287be749c41a0ec933638`

The current source imports only the accepted `Actual` 和 `NineFlankScalar` modules. It does not import the pending `RunCompletion` draft. The local `Actual` source hash `fabc1abdd68eb919095ef5bc21589c76d6024e101c83272082576841160c689f` matches its existing successful compile/replay receipts. The local `NineFlankScalar` source hash `dd61a631ca188cb78e5da7168bd738ac92c328dfdcab45b0ab54c93910155977` matches its existing successful replay receipt. These existing receipts were read; their commands were not rerun.

## Canonical source 和 actual clock

The source specifies the ordinary positive numeral `9900999910090091` with sixteen least-significant-first digits

`[1,9,0,0,9,0,0,1,9,9,9,9,0,0,9,9]`.

`canonical_source` proves all four fields of the accepted `DecimalDigits.Canonical`: positive width, digit bound, positive leading digit, 和 exact positional value. Digits outside the declared width are irrelevant to that definition. The digits, numeral, coefficient rows, carry rows, 和 orbit literals in the Lean source match the fixed record text.

`actual100` uses the actual deterministic carry recurrence at widths `16,17,17`, with terminal carries `1,0,0`. `firstRow` 和 `secondRow` use the accepted overflow-dependent `nextColumns`, so the rows are successive outputs of the same source. No free carry assignment or independent intermediate source is introduced.

## Whole first-successor property

The recorded first successor is

`[1,10,9,0,9,9,0,1,2,1,0,9,9,0,9,10,1]`.

Every listed entry belongs to `LowSource s := s ≤ 4 ∨ (9 ≤ s ∧ s ≤ 14)`. The theorem `whole_first_profile` covers all seventeen indices, including both exterior outputs. Its finite case split covers exactly `0 ≤ i < 17`; no unproved regularity or symmetry premise is inserted.

## Both maximal original nine runs

The original coefficient row has nines precisely at indices `5,6,9,10`. The source proves this fixed-word fact, then derives the exhaustive maximal-run alternatives `[5,7)` 和 `[9,11)`. The left/right nonnine hypotheses eliminate a start at `6` or `10`; the stop coefficients at indices `7` 和 `11` exclude extending beyond those stops. The resulting actual flank pairs are `(18,10)` 和 `(10,18)`.

Both pairs satisfy the accepted `LongNineFlanks` predicate through its high/high clause, because `HighNineFlank 10` 和 `HighNineFlank 18` hold. Thus `all_maximal_run_flanks` is about the actual flanks of every maximal run in this one word. It does not substitute some allowed pair chosen separately for each boundary. The fact that the accepted finite predicate has seventy-five allowed ordered pairs is reused; no enumeration was performed for this review.

## Actual carry failure 和 palindrome scope

At first-row index `5`, the coefficient is `9`, the left incoming carry is `0`, 和 the reflected incoming carry at `17 - 1 - 5 = 11` is also `0`. Therefore the exact accepted predicate `LowGuard 9 0 0` fails. The corresponding second-row coefficient is `18`, matching `second_has_eighteen`. This identifies the missing actual carry condition even though the first alphabet 和 original flank projections hold.

The record 和 source use the same four orbit literals:

| Step | Numeral | Palindrome assertion |
| --- | --- | --- |
| 0 | `9900999910090091` | false |
| 1 | `11801900110080190` | false |
| 2 | `20909901210991001` | false |
| 3 | `30929802421981903` | false |

The first three numeral strings already have different first/last digits. The fourth has matching exterior digits but differs internally. In Lean, the first three branches are closed `decide` proofs. The final branch intentionally uses the accepted `canonical_hundred_palindrome_iff_small`: a third palindrome would force every second-row coefficient to be at most `9`, contradicting the same actual coefficient `18` at index `5`. All three clock hypotheses remain present in that application.

The final existential theorem states that one canonical actual100 history satisfies the whole first-successor alphabet 和 every maximal-run flank condition while having no palindrome at steps `0,1,2,3`. This correctly demonstrates insufficiency of those projections for a palindrome by the third step. It does not assert occurrence in the orbit of `196`, all-time non-palindromicity, a counterexample to P196, or insufficiency of the full actual carry criterion. The earlier fourteen-column candidate is not used by this theorem.

## Lean elaboration review

The theorem call to `canonical_hundred_palindrome_iff_small` matches its accepted binder order 和 widths. The nested conjunction projections of `actual100`, definitional `change secondRow 5 ≤ 9`, nested existential constructor, `rcases` alternatives, 和 finite index partitions are consistent with the inspected definitions. `LowSource` 和 `LowGuard` are unfolded before their direct decisions, while `LongNineFlanks` has an accepted decidability instance. `Palindrome` also has an accepted decidability instance. The accepted `reverseFuel` exits when the numeral reaches zero, so the large literal fuel does not require a linear walk through the entire numeral value.

One likely strict-lint issue remains: the named parameter `ha0 : 0 < a` in `maximal_run_locations` is logically redundant after the explicit nine-position alternatives. No direct reference uses `ha0`; the generated `omega` certificates may also omit it. Lean 4.19's default unused-variable linter checks declaration parameters even in tactic proofs, so a warnings-as-errors gate may reject this declaration. Renaming this binder `_ha0` is a harmless remedy if needed; the theorem's propositional API stays identical. This is a source-level prediction, not an observed Lean error. The source was not modified by the reviewer.

No further elaboration or mathematical specification defect was found during this bounded read-only review. Acceptance still requires the parent's queued compilation, kernel replay, 和 imported-axiom audit against the exact selected source.
