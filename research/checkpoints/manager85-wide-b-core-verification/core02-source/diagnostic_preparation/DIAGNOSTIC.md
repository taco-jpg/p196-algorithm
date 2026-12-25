# Static proof-localization diagnostic

Status: **SOURCE_ONLY_NOT_COMPILED_NOT_AUTHORIZED_FOR_NATIVE**.

The complete public statement of author57's `X07WideBMiddleFour.four_digit_middle_cases` remains byte-identical. The draft preserves `import Std`, all 19 natural parameters, all 22 hypotheses, both complete 19-equality alternatives, 和 the original final `#print axioms`. Every new declaration is private. No source input, controller, gate, publication selector, authorization, or failed-attempt file was modified.

The parent observed compile return code `-9` after `805.872645460` seconds, an empty log, no generated object, 和 unstarted replay/audit. Outer session `74296` returned `1`. Kill origin remains **UNKNOWN**. This static review does not identify a failing tactic, an OOM event, a timeout, or a performance cause.

## Finding

No invalid arithmetic implication was identified in the bounded static review. Each original `omega` step has a much smaller sufficient context than the entire recurrence system. The original proof places 23 literal `omega` occurrences in the public proof: 21 intermediate goals 和 two final combinators applied to 19 goals each. These are source counts, with no measured per-tactic runtime.

The isolated draft moves arithmetic into 21 private lemmas, each receiving at most six arithmetic premises. The public proof contains no `omega`. Seven carry bounds reuse one two-premise helper; two pair bounds reuse one three-premise helper. Final digit equations use small local recurrence helpers, then both cases follow by rewriting one fully specified normalized conjunction. The two public digit bounds `hy0` 和 `hy1`, unnecessary for this selected arithmetic route, remain in the exact public type 和 are explicitly retained as a conjunction. No warning option or verification gate is relaxed.

## Sufficient contexts for the original calls

Natural nonnegativity is implicit. The sets below are small sufficient sets, with no claim of global or cardinality minimality. Lean has not checked this table or draft.

| Original goal | Sufficient premises | Local justification |
|---|---|---|
| `hr1 : r1 ≤ 1` | `ha, h0` | `10*r1 ≤ a ≤ 18`. |
| `hr2 : r2 ≤ 1` | `hb, hr1, h1` | `10*r2 ≤ b+r1 ≤ 19`. |
| `hr3 : r3 ≤ 1` | `hb, hr2, h2` | `10*r3 ≤ b+r2 ≤ 19`. |
| `hc1 : c1 ≤ 1` | `hx0, hx3, hA, g0` | `A ≤ 18`, hence `A+1 ≤ 19`. |
| `hc2 : c2 ≤ 1` | `hx1, hx2, hB, hc1, g1` | `B ≤ 18`, hence `B+c1 ≤ 19`. |
| `hc3 : c3 ≤ 1` | `hx1, hx2, hB, hc2, g2` | `B+c2 ≤ 19`. |
| `hc4 : c4 ≤ 1` | `hx0, hx3, hA, hc3, g3` | `A+c3 ≤ 19`. |
| `hr10 : r1 = 0` | `h0, h3, hx3` | `10*r1 ≤ a ≤ x3 ≤ 9`. |
| `hr23 : r2 = r3` | `h1, h2, hr10, hx1, hx2, hr3` | `x1+11*r2 = x2+10*r3`, with `r3 ≤ 1` 和 both digit bounds. |
| `houter : A = 2*a+r3` | `h0, h3, hA, hr10` | Substitute the zero carry into the outer-digit sum. |
| `hinner : B+19*r3 = 2*b` | `h1, h2, hB, hr10, hr23` | Add the two inner recurrences after identifying their carries. |
| `hc14 : c1 = c4` | `g0, pal0, g3, hy3, hc3, hc4` | `10*c1+c3 = y3+9*c4`, with `c3,c4 ≤ 1`. |
| `hA11 : A = 11*c4` | `g0, pal0, hc14` | Substitute `y0 = 1+c4` 和 `c1 = c4`. |
| `hr34 : r3 = c4` | `houter, hA11, hr3, hc4` | `2*a+r3 = 11*c4`; parity identifies the two bits. |
| `ha5 : a = 5*c4` | `houter, hA11, hr34` | Cancel after substituting `r3 = c4`. |
| `hB23 : B = c3+10*c2` | `g1, g3, pal1, hA11, hc14` | The two equal output digits cancel. |
| `hc23 : c2 = c3` | `hB23, g2, hy2, hc2` | `11*c2 = y2+9*c3`, with `c2 ≤ 1` 和 `y2 ≤ 9`. |
| `hB11 : B = 11*c3` | `hB23, hc23` | Substitute `c2 = c3`. |
| `hc34 : c3 = c4` | `hinner, hB11, hr34, hc3, hc4` | `11*c3+19*c4 = 2*b`; parity identifies the two bits. |
| `hb15 : b = 15*c4` | `hinner, hB11, hr34, hc34` | Cancel after substituting the equal bits. |
| `hc4cases` | `hc4` | A natural number at most one is zero or one. |

## Final reconstruction

The public draft derives `r2 = c4`, `c2 = c4`, 和 `B = 11*c4` by equality transport. The four first-pass digit equations then give `x0 = 5*c4`, `x1 = 5*c4`, `x2 = 6*c4`, 和 `x3 = 6*c4`, each from its own recurrence 和 the already derived scalar/carry values. The shared second-pass helper derives each of `y1`, `y2`, 和 `y3` as `2*c4` from its own recurrence. `pal0` supplies `y0 = 1+c4` directly. Rewriting `c4 = 0` or `c4 = 1` in the explicit 19-field conjunction replaces the two final 19-goal arithmetic searches.

## Files 和 limits

`prepare_candidate.py` assembles the unchanged public declaration with `helpers.lean.txt` 和 `proof_body.lean.txt`. Its only operations are local source reads, source assembly, hashing, 和 static assertions. `candidate_static_receipt.json` records the exact source, complete statement, draft, 和 builder identities. The actual candidate is `X07WideBMiddleFour.lean`.

No Lean elaboration, strict-warning check, object generation, replay, axioms check, or timing comparison occurred. Every private proof 和 API spelling remains uncompiled. Root must retain the original failure evidence 和 independently review any later source/control amendment before choosing a retry. Mathematical credit remains with57; the draft supplies no canonical/main acceptance 和 no resolution of the actual196 route or P196.
