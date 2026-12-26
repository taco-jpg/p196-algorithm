# Measured TenTwelve unused-binder repair

The original strict compilation reported unused `hx` and `ha` binders at line 962, and an unused `hx` binder at line 990. This source adds one leading underscore to each of those three private binder names.

The first two edits are in `growing_three_second_scalar`; the third is in `growing_three_third_bone_scalar`. Their hypotheses remain in the context with identical propositions. Every proof body remains byte-identical. No hypothesis, conclusion, tactic, import, option, public declaration, or imported audit statement is removed or weakened.

The selected 74,363-byte failed source matches the genuine reviewed 61105 source byte-for-byte. The repaired source is 74,366 bytes. SOURCE_DELTA.json preserves all three sequential substitutions and reverse-order inverses. The exact inverse recovers the complete baseline source.

## Verification

The author checker executed 121 static identity/API checks, with zero failures. It checks all 79 declarations, all proof/definition bodies, the two changed private headers, all four whole public declarations, all four complete audit types, imports, options, and axiom-print commands. The 8,469-byte audit is unchanged. These checks do not establish Lean acceptance.

The genuine baseline independent report is e93357e47bfa48c68c7272bcc56beff65bd5121e. R134 owns the independent incremental review of the actual repaired pair. The first two public/audit raw slices retain their inherited leading-layout difference; all four trimmed complete propositions match exactly.

## Original-run partition

Root's once-collected run 51948507121 / job 160614847057 accepted NineFourteenTenTwo through its three stages before the TenTwelve strict-compile failure. The accepted earlier module remains reuse-only. FourEleven and Source35 were unattempted. Root retains the original endpoint and native execution roles; this repair performs neither.

The original three diagnostic lines are durably saved at 06781b2d96afd0c0fbb0040da6e1fb9c973c1662, under the original run's TEN_TWELVE_ORIGINAL_DIAGNOSTICS.txt. Its complete 412-byte text was read and hash-authenticated, and all three line/column/binder identities match this repair. PROVENANCE.json binds that saved text and Root's original partial-acceptance receipt without acquiring an original endpoint or rereading the complete original terminal.

## Status

Source-only, native pending. The public mathematical claims are unchanged. A future authorized native retry must determine whether the three warnings are resolved under the strict original compiler settings.
