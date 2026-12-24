# Checkpoint18: accepted common-exit word 和 full T5 exclusion

**P196 remains unresolved. Eight FullGauge modules /47 registered endpoints are Lean verified. IncomingFourCore remains SOURCE_ONLY.**

Actual accepted source: [eb1d94e1319873e5721ca50a1e0bb0729fab2d0c](https://github.com/taco-jpg/p196-algorithm/commit/eb1d94e1319873e5721ca50a1e0bb0729fab2d0c). [Run51665836028](https://github.com/taco-jpg/p196-algorithm/actions/runs/51665836028), job159705975097, succeeded. Research comment8046293885 records this acceptance. This checkpoint publishes existing evidence 和 metadata; it changes no Lean source, verification controller, workflow, or toolchain.

## Exact mathematical gain

For $k\ge4$, the SAME bounded decimal digit list $A$ with length$k$ 和 value $12\cdot10^{k-2}-22$ must equal

$$A=[8,7]\mathbin{+\!+}[9]^{k-4}\mathbin{+\!+}[1,1],$$

with least significant digit first. Its actual signed-difference prefix is$[7,6]$. Fixed padding is retained by appending the same leading1 to both bounded words, then consuming the established canonical digit-recovery theorem. No separate canonicality or independent prefix hypothesis is required.

A full T5 source at quotient $88\cdot10^{k-2}+22$ would force that same complement witness but require signed prefix$[1,5]$. Hence

$$\neg\operatorname{FamilySource}(k,88\cdot10^{k-2}+22)\qquad(k\ge4).$$

The width-four boundary follows from the source predicate's minimum width; larger widths use the actual reconstructed witness. There is no parity restriction. Reindexing gives the original-width statement

$$\neg\operatorname{FamilySource}(h+1,88\cdot10^{h-1}+22)\qquad(h\ge3).$$

Accepted module: `P196.X07FiveReturnFullGauge.CommonExitWord`, source SHA256 `5a0252a4e2aa693cd302f3c2d9a9722974fa69f49a43eed87d71ab5053c12217`. Its sole direct import is accepted `Main`. The four namespace`X07FiveReturnFullGauge` endpoints are `common_exit_complement_word`, `common_exit_complement_signed_prefix`, `common_exit_no_full_five_source`, 和 `next_exit_no_full_five_source_from_word`.

These are whole-word identification 和 same-exponent source-exclusion statements. They supply no new scalar dynamics, ordinary-orbit timing, T4 classification, reachability from196, complete return-family closure, or infinite palindrome-free orbit. The ordinary first exit still prevents an unguarded identification with later scalar iterates.

## Actual acceptance 和 retained objects

The unchanged canonical verifier selected8 modules, audited47 endpoints, reused7 accepted module keys, 和 performed exactly1 fresh official same-object replay. Incomplete checks:0. Both old-input postchecks passed; all45 prior accepted entries remained unchanged. Final ledger:46 entries. Imported audits contain only `propext`, `Classical.choice`, 和 `Quot.sound`.

| Binding | SHA256 |
|---|---|
| Canonical report | `293e5353f6fe8547bcc32a7316f5b5b677647de93d9e419f9853b89ad4f01a51` |
| Runtime receipt | `fa9eb4eaf8a037bb625393bcf1d22a7a34b9fadc63590317040900e1391d8180` |
| CommonExitWord accepted key | `216f52e640a591050f26c2407099229889fb3bffe28e57b577c95dc5a2a84229` |
| Terminal intake | `6c8be19f238218f8e01fb02b62430a5de81bc46868c0f797ddbb760fefa9b190` |
| Per-module receipt | `bf90c0df2311f66270f201de8e27651f68aed85a1b1f93423c782e7beb218e59` |
| Accepted-eight donor descriptor | `802a3985404bea009c0ca1c0812eb03225e2920ffc06760509f8dfe668b0243f` |
| Independent raw review | `6db36d08f4640227f9f19d2ce6ee491e50955aa0b0516f26d4df1742d1711b6e` |
| Independent receipt review | `849dd65e1981d18bc2bc546cb9d212f5edcb8ab37c187bf438fb008573db1e87` |

The complete original [accepted-artifact.zip](accepted/eb1d94e1/accepted-artifact.zip) is artifact17800103506:1,365,758 bytes,107 files, SHA256 `7e05fb40150a614fb86edcbd99c3d409322f839faab719351644d63f52fb0103`. It retains all eight actual source/object/trace triples,56 Lake auxiliary files, the raw46-key ledger, runtime identity, emitted logs, controls, 和 audits. Per-module receipts recompute keys from the exact toolchain text plus the same `.olean` 和 `.trace` bytes. Raw 和 reformatted ledgers retain distinct byte hashes but equal mappings.

The original38 dependency objects remain in immutable artifact17795473441/run51653028348, bootstrap SHA256 `c502b1c447ba1f9f5dee335a52b0ba1243b7a9d8ca197c89080f3231918b1b26`. The accepted-eight descriptor retains their genuine fresh keys. No historical92af key is attached to a different object. Lean4.19.0 和 official checker source`e11f65c651edd58d68ba260015d2bfde5102cd7f` remain pinned. Actual run duration was33 seconds; the API reported0 billable milliseconds, without implying a monetary charge or measured resource usage.

## Failure history 和 interruption recovery

Common1 source`8a4b8e51b7976ab96b720eb16feac1206ed3d11a`, run51663834325/job159699316833, failed on a power rewrite affecting both sides 和 an unreduced `congrArg` equality. The two-fragment repair changed no public theorem statement. The retry preserved the controllers, runtime pins, accepted45 inputs, 和8/47 scope.

Complete failure artifact17800275836:100 files,1,221,718 bytes, SHA256 `1043ffcf17a7a90e4c3012279697e42db43fe9c150e8361d49c488245a853cef`; permanent Git blob`484d7ca16a3db70fb9cf40d6666a27d542180a03`. Failure report SHA256 `207e4ae255c9ae22c9f9bc21c1c76412ac21573652f425f3476d4f57d1e23d6d`; intake SHA256 `578f589a36b8af3d214adbb97304c4ab11dd63ee16c25d9c59f791e876da8578`. The partial Common `.ilean` remains failed, unreplayed, 和 unaccepted; no `.olean` or accepted key was produced.

After scratch-directory loss, the original failed ZIP, all100 members, raw log/metadata, inventory, 和 intake were restored. The inventory 和 intake match their pre-loss hashes. The Common2 source, manifest`ad02d987...`, 和 workflow`4d7f6422...` also match their original seals. Historical review prose`f38d79a9...` 和`93518c09...` was not recovered. The separately named replacement review`review_delta_recovered.md`, SHA256 `36ca3d145e3c11c4a7d2609d19cd00e1e5ed960dceb972e56d568041c9f5ab35`, makes no claim to those old bytes. The subsequently completed native gate supplies mathematical acceptance.

## Remaining Core obligation 和 research ownership

`IncomingFourCore.lean.txt`, SHA256 `b46aa0cc4562310093ac5ee9741d94b1d3faa23442ca4de9e714f08b24be3cab`, remains SOURCE_ONLY. Its two endpoints `original_four_signed_prefix` 和 `next_exit_no_four_family_source` have no new compile/replay/audit acceptance. The preserved `FourFamilySource` predicate retains the original family Bool, parameter, whole signed word, quotient, width, 和 guard. Its proposed original T4 same-width obstruction is outside the present acceptance; physical ordinary-orbit wrappers remain excluded.

Frozen source-inventory SHA256 `9f09efb3e1888bc3987dc8411d1d314f34a1159bc54801c5717dabe734916b40` covers54 modules. It was prepared as52 existing modules plus CommonExitWord 和 Core; CommonExitWord is now accepted. This source inventory is not a merged object ledger. Researcher19's ten Core imports have original standalone compile/replay receipts without canonical Lake traces/keys. Twelve matching-source/different-object shared variants remain distinct. No trace, key, or contextual interchangeability is fabricated.

Researcher19 retains historical-object recovery ownership. Researcher71 retains canonical first-positive-larger-return minimality 和 its full-fibre wrapper, including the three handed-off Main endpoints. Manager85 retains the distinct frozen six-source/36-endpoint current-main integration packet; FastAbsorption, CommonExitWord, 和71's minimality remain outside that packet. This eight-module result does not widen those assignments or establish repository-wide current-main acceptance.

The pending Core route requires its own compliant control review 和 actual gate. This checkpoint launches no native work, changes no workflow, 和 moves no main ref.


## Additional complete source preserved before the next gate

IncomingFourWidth source afb217a991840f1d5e933ef301f3d90cb419e6704dcca83c8015020353c9831e,8020 bytes, supplies six complete uncompiled endpoints: positive signed-head complement bounds/length, actual original T4 quotient length, common quotient length, width-free T4 exclusion, 和 arbitrary-target-width fullT5 exclusion at the SAME quotient. Independent static review395de33cc98b98be88156a987ebbec9af449d38672ecbe6cc7346961cb432852 passed. The historical source checkpoint's pending-review sentence is superseded by this exact review; no native acceptance follows yet.

The reviewed Core route1be1ed38 和 exact53-input contract417db569 are preserved in core-route/. They specify direct new-target strict compilation, official SAME-object replay, imported complete types/axioms, zero old proof re-execution, 和 canonical_gate:false. The original19 two-part accepted input bundle already supplies its ten standalone objects. Missing Lake metadata is not synthesized; twelve historical shared object variants remain distinct provenance. Runtime is preparing one reviewed research gate for frozen Coreb46 和 Widthafb217a9; no gate for those sources has run.
