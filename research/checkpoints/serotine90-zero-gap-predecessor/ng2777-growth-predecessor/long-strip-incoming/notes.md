# Exact full-profile incoming control

Status: complete Lean source, independent fixed-data arithmetic checked; native pending.

## Scope

The fixed predecessor is 18000300000000000820232799929999999999423947594. Its actual next number is 67575232500000000813232523132799999999424247675, whose complete47-column paired row is the imported control's seedColumns. The reached canonical digits differ from the old seedDigits. The theorem does not assert a predecessor for the old seed number, occurrence in the original196 orbit, or an inverse classification.

The five exact numeric values are:
0: 18000300000000000820232799929999999999423947594
1: 67575232500000000813232523132799999999424247675
2: 125249475000000000536365046364599999999947505251
3: 277755224999999996000005609999600000000522447772
4: 555499450000000002999912110000299999999945005544

Widths are47/47/48/48/48 and the four clocks are0/1/0/0. Modulo99 residues are22/44/88/77/55; modulo9 residues are4/8/7/5/1. All five values are divisible by11 and nondivisible by3.

## Source reuse

The sole direct import is ZeroGapTwoSevenSevenSevenLongStripControl, selected source32ed386168aab7dff3e6ef83125b60d881bb85f1. That import is source-reviewed and still native pending. This consumer must wait for its genuine acceptance before its own native gate.

The public theorem calls physical_long_strip_divisible_eleven_control once and extracts its entire42-field witness. Exactly six seed-specific fields are replaced at positions1,2,5,9,35,39: reached positivity, reached-to-middle numeric edge, reached canonical digits, reached finite column representation, reached divisibility by11 and reached modulo9 residue. The other36 field types are byte-exact. The full old type is mechanically recovered by reversing those two literal substitutions and the theorem name.

Eleven facts are appended: parent positivity, parent-to-reached numeric step, parent canonical digits, complete parent column representation, parent admissibility, parent terminal carry0, nextWidth47, complete emitted-digit equality to reachedDigits, complete nextColumns equality to seedColumns, parent divisibility by11 and parent modulo9 residue4. The final constructor has53 fields in this exact order. All downstream physical joins, numeric steps,12-field middle profile,13 fifth-entry facts, complete nine strip3..16 and marker17 are retained.

## Proof construction

Three explicit finite functions define parentDigits, parentColumns and reachedDigits. Both private List.range47 certificates use ordinary kernel decide and exact List.all_eq_true/List.mem_range extraction. The parent certificate proves its canonical digit bound and paired representation. The reached certificate proves its own bound and representation plus the entire actual output/nextColumns incoming edge. No nested multi-step reduction or parallel column definition is introduced.

The two new numeric edges use FoldedDecimal.step_eq_word_value with the SAME literal canonical row and finite column representation. Canonical uses its four accepted fields. Parent admissibility is transported by NormalizationBridge.canonical_admissible and admissible_congr. No shared11/general inverse theorem is rederived.

## Reproduction and preservation

Root supplied data 63fd4ba51d26d3ccef21c47cc79b8bd1cfcc0669, search 13c0af0dda1cb4352f188f7af1817d85b7d5d2a1, and direct verifier cc3d11b7039ecdcc82009f5081aa4e940181ef38 were read; neither supplied executable was run. An independent fixed-five-number JS check reconstructs every digit, paired coefficient and carry cut, then checks all four numeric/digit/paired edges. Its code is ce1c6698cf2fc7dbc6c24c6c865f029cecf6dc81 and full result is d9c4cb8a59a8fdd0f8e06e7b5483434e18f8071b. All16 data checks and21 source checks pass.

Substantive partial 971fcc79a163e8ec54639107b2b5176bfd5a888f is preserved. Full source f6aeedf0be06279291d97d9414fe3cc28051467f extends its exact prefix; reversible extension a2ab6ce096106fb008dafb1d54612b2d7661e438 recovers the entire partial. Exact public API and53-field mapping: e8e28287b0a92b25a56357c5dc6d1ccc5bac627d.

No Lean/Lake/controller/native execution, inverse census, proof replay, workflow/log/payload operation or ref mutation occurred. The public audit remains native pending; no runtime success is claimed.
