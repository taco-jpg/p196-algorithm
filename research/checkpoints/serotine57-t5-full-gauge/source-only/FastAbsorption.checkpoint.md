# Full T5 scalar absorption: source checkpoint

Status: **LEAN VERIFIED** for all seven public endpoints at source SHA256 `35d61d971d01d362419e519911edad40f33e7871ea56d3543dee0128f0ba0552`. Hosted run `51662496770` at commit `46679bd7dc43e0446bc28832cdd8ca9e7c8bcf1b` passed compilation, official kernel replay, 和 all seven imported endpoint audits with only the standard allowed axioms. The canonical report SHA256 is `226ee2d70de4640678938ee39d6e303f30c7e7cd04f74b171eef1745b1e928e3`; accepted key `76bb8a266174a75f4bd3aec6c9818be4570caeb68cb4a03e1c49d74d32bd48cd`. Parent intake 和 independent reviewer binding confirmed this acceptance. The preparation freeze remains a historical source-only snapshot; this acceptance supersedes that preparation status. The earlier failed run 和 its repair remain documented below.

Source: `FastAbsorption.lean.txt`, module `P196.X07FiveReturnFullGauge.FastAbsorption`, SHA256 `35d61d971d01d362419e519911edad40f33e7871ea56d3543dee0128f0ba0552`. The exact endpoint list 和 source inventory are in `FastAbsorption.source-freeze.json`. The earlier weaker draft remains byte-for-byte in `history/FastAbsorption.a0c4b257.lean.txt` with its original SHA256 `a0c4b25763c3e6e38c2d34d8018e48c4277031dcbba4cb33607cec29bb045791`.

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

## Actual Fast1 failure 和 minimal repair

Commit prefix `5b0d5439`, run `51661195743`, job `159690569277`, failed only at the private `scalar_orbit_add` successor proof. The remaining goal was `quotientStep` applied to each side of the induction hypothesis. The repair explicitly uses `Nat.add_succ`, `change`, 和 `congrArg X07GuardBridge.quotientStep ih`. All seven public statements 和 bodies are unchanged. All 44 staged accepted inputs were preserved. No new official replay or imported audit occurred; diagnostic prints containing error-recovery `sorryAx` are not acceptance evidence. The full log is `hosted_verify/fast1/execution/job.log`.

The failed c04 source is preserved at `history/FastAbsorption.c04cf89c.lean.txt`. The updated source-freeze SHA256 is `2794a268450f3bac6c61f3297bbee1cbcdea53fb437be482c6dd6a9c68d3ddc5`.
