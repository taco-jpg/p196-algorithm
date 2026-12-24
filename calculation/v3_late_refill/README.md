# Actual V3 continuation computations

All outputs here are **finite computational evidence**. Mathematical theorem status belongs to the source-specific Lean receipts in reports/verification and reports/V3LateRefillCheckpoint.md. P196 remains undecided. Physical definitions are pinned to f0226331937874c910faa84d6bf48c4f426e94a3; the simulation reads its unchanged N76AssemblyMod11/Data.lean fixture.

## Reproduction

Run from the repository root:

```bash
node calculation/v3_late_refill/right_map.mjs --max-steps=1000 --max-width=180
node calculation/v3_late_refill/internal_reframe_scout.mjs
python3 calculation/v3_late_refill/full_correlated_trace.py --out /tmp/v3_full.json
python3 calculation/v3_late_refill/unpaired_channel_trace.py --input /tmp/v3_full.json --out /tmp/v3_unpaired.json
python3 calculation/v3_late_refill/literal_template_trace.py --input /tmp/v3_unpaired.json --outer 2 --limit 300 --out /tmp/v3_literal_outer2.json
python3 calculation/v3_late_refill/original_source_repair_search.py --out /tmp/v3_source_search.json
python3 calculation/v3_late_refill/correlated_recut_scout.py --limit 160 --outer 4 --inner 40 --out /tmp/v3_recuts.json
```

The literal trace also has saved runs with --outer4 和 --outer8. Each outer choice defines a separate starting integer at phase66. Compressed .json.gz receipts are ordinary lossless gzip JSON; their uncompressed row arrays retain actual complete words, counters, cuts, normalization exits, decimal-step comparisons, 和 formal-margin flags.

## What was checked

- right_map: eight RIGHT-only construction parameters, at most1000 steps, width180. Six previously established control transitions are retained. Every run hits the explicit width limit. LEFT compatibility is omitted; this does not exclude a physical return.
- internal_reframe_scout: parameters0..7, phases9..308, source width≤200, new cap lengths1..20, neutral lengths1..12. It records exact internal factors dual(S)++9^j++S. Physical attainment is not asserted. InternalRelocation supplies the separate proved reserve-spending theorem for its precise frame relation.
- full_correlated_trace: five actual original prefixes, exact first-five gauges[1,1,0,1,1], phase9 cap/trim2 assertions. The full mwNextJ equation, LEFT port, exact recut, ordinary decimal step, 和 nonpalindromicity pass phases4..17; canonical complementary absorption first fails18.
- unpaired_channel_trace: the first two original prefixes continue with independent LEFT/RIGHT words through65. Actual channel inputs first become(0,0) at66, with neutral224 和 inner112. This is a neutral9 representation failure.
- literal_template_trace: removes the neutral9 restriction. Outer2 loses the sufficient a≥2 proof margin at92, while direct ordinary equality remains true through266. The first candidate equality failure is267, with outer0 和 another missing U tile; its source integer is still nonpalindromic. Outer4 和8 pass through phase300, ending with outer1 和5 respectively, inner81. Observed missing-LEFT-tile phases91,179,267 have spacing88. This is no recurrence theorem.
- original_source_repair_search: all original P=U0++suffix with suffix length0..3 和 coefficients0..18,7240 cases total. Linked-source counts by length are0,2,17,213. No tested linked source has phase15 terminal16. The separate SourceTerminalData/Semantics/OriginalTerminal15 package supplies the proposed all-width argument; its verification status must be read from the receipt, not inferred from this search.
- correlated_recut_scout: two original prefix choices, neutral parameters0,4,12,32, outer4,inner40, phases4..160. Every generated step is checked by direct decimal addition 和 exact maximal U/V recutting (the first five V cuts remain fixed). Every candidate is a literal complete-word equality J=P++dual(S)++9^j++S; at most two actual inner tiles are debited. The zero-neutral-parameter case starts below the uniform eleven-edge theorem's reserve hypothesis, so it relies on its direct finite checks. After phase18 the retained cuts have cap lengths1 or2, neutral1, debit0, with actual opposition. Recovered phases are31,32,57,58,109,110,135,136. These are no wider-prefix refill witnesses. The finite account does not establish the global Accounted-chain hypothesis of InternalRelocation.

## Interpretation of outer losses

The protected rec0 front claim in historical issue481/comment6570922468 is PAPER PROOF. The actual V3 B39/U20 background is identical, but a matching88-step sample is not a verified closed-state capture. reports/V3ProtectedFrontApplicabilityAudit.md records the missing physical soundness/certificate obligations. The newer same-carry adapters reuse PaperRunRewrite 和 AbsorbingBand; they do not make the finite interface or stock conditions disappear.
