# Full T5 scalar absorption: source checkpoint

Status: **SOURCE_ONLY; STATIC REVIEW PASS**. The seven public Lean proof bodies are complete drafts. No compilation, official replay, or imported axiom audit has been performed for this module. All files are outside the verified source tree. The exact-hash review is `review_fast_absorption.md`, SHA256 `085ae8a52fb00ffbf583200bdf644fdea462ba4c520d7f81b4b58003f5760c4e`; it identifies no concrete mathematical or API blocker.

Source: `FastAbsorption.lean.txt`, module `P196.X07FiveReturnFullGauge.FastAbsorption`, SHA256 `c04cf89c3370dae54f0c65db652493f95e7f7769c6cb70cdd00a03e8e4b130bb`. The exact endpoint list 和 source inventory are in `FastAbsorption.source-freeze.json`. The earlier weaker draft remains byte-for-byte in `history/FastAbsorption.a0c4b257.lean.txt` with its original SHA256 `a0c4b25763c3e6e38c2d34d8018e48c4277031dcbba4cb33607cec29bb045791`.

## Mathematical statements

Write `F = X07GuardBridge.quotientStep`. For the exact existing `FamilySource h q` predicate:

1. `decimalLength (F q) = h+1`.
2. `F q % 11 = if h % 2 = 0 then 10 else 0`.
3. `11 ∣ quotientOrbit q 2`.
4. For every positive `t`, `quotientOrbit q t % 11 = if t = 1 ∧ h % 2 = 0 then 10 else 0`.
5. No positive later scalar iterate belongs to any even-width full T5 fibre.
6. In any positive charge-two scalar orbit, an even-width full T5 occurrence at time `t` satisfies the sharper bound `t < 5`.
7. That occurrence has no earlier full T5 source of either parity, 和 it is the unique even-width full T5 occurrence on the entire scalar orbit.

The sharper ancestry bound uses the next state: an even-width source at time `t` forces residue ten at time `t+1`, contradicting the accepted absorption theorem whenever `6 ≤ t+1`. This removes time five from the earlier bound `t < 6` without a finite search.

## Existing foundations reused

The only explicit import is accepted `P196.X07FiveReturnFullGauge.Exit`. Its closure is the earlier 38 accepted imports, the four accepted full-gauge modules, 和 Exit: 43 existing modules. The additional accepted Ancestry module is unnecessary here. The 54 missing imports needed by the broader Compatibility draft are unnecessary here too.

The draft uses `realization_quotient_length`, `familySource_even_mod11`, `familySource_exits_guard`, the existing guarded first-step identity, `paddedReverse_lt`, canonical decimal-width APIs, the accepted scalar mod-eleven law, the existing scalar map equivalence, the established preservation theorem, 和 the accepted six-step absorption theorem. Its two private lemmas only extract the existing source width 和 express the scalar iteration semigroup identity.

No accepted trajectory, predecessor classification, finite-width census, or general absorption theorem is reproved. Researcher71's ordinary larger-return minimality scope is untouched.

## Scope boundary

The first ordinary addition exits the original fixed-exponent guard. Later conclusions here concern the same untruncated **scalar** orbit, not an asserted representation of the later ordinary integer orbit. The module does not exclude odd-width full T5 sources at arbitrary later scalar times, does not classify unguarded ordinary excursions, 和 does not resolve P196.

## Verification handoff

Source-only checks confirm seven public theorem declarations, matching seven axiom-print commands, two private support lemmas, the single expected import, 和 absence of `sorry`, `admit`, or custom axiom declarations. These textual checks supply no compilation credit. The assigned reviewer inspected the actual frozen bytes; the parent owns any hosted canonical gate, imported endpoint audits, publication, 和 acceptance updates.
