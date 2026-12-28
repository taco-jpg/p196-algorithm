# FourEarlierIExclusionCertificate — independent source review

Selected source: 824c6fae9ec82f7b70ce68364073054864fa67fa.
Selected imported audit: d52b17ebd54d9d20b2bac1b3174457ed0e031088.

Status: PASS_SOURCE_DATA_API_ONLY_UNCOMPILED. The selected comparison completed 1,074 checks with 13 findings. This is a source/data/API review; no Lean compiler, native checker, host probe, inverse calculator or accepted proof was executed.

## Mathematical scope

The generic theorem keeps exactly eight arguments: n, t, positivity of n, 4 ≤ t, d, L, Canonical (orbit n t) d L, and 5 ≤ L. It excludes the eleven listed I prefixes. The starting integer remains arbitrary and positive; no selected seed, future guard, additional width or actual-orbit witness is introduced.

The new rank tree contains 41 nodes: 40 exact saved table rows and the accepted rank-zero leaf [1,2,18,16,17]. The 31 predecessor edges all end at a node with lower rank. Each row proof extracts the complete inverse equation from the corresponding table's checked_rows theorem; it does not replace the complete predecessor relation with a favorable subset.

The existing zero-rank leaf is reused through checkedRows_closed. If its inverse list had a member, the accepted closure theorem would produce a natural rank strictly below zero. This argument reuses the old certificate instead of reevaluating its inverse.

The source's explicit CheckedRows change proposition and nested conjunction term were parsed independently. Every row_i occurs at its exact tree position. All 41 five-word width conflicts use the exact public EarlierFiveAncestryCuts.shortWidthConflict definition.

| Excluded I prefix | Rank |
| --- | ---: |
| `[2,5,17,14,15]` | 1 |
| `[13,7,8,2,18]` | 3 |
| `[13,7,17,2,9]` | 1 |
| `[13,7,17,2,18]` | 0 |
| `[13,7,17,11,18]` | 1 |
| `[13,16,8,2,9]` | 3 |
| `[13,16,8,2,18]` | 3 |
| `[13,16,8,11,18]` | 3 |
| `[13,16,17,2,9]` | 3 |
| `[13,16,17,2,18]` | 3 |
| `[13,16,17,11,18]` | 0 |

All excluded roots have rank at most 3. The full twelve-operand application of numeric_time_le_rank therefore yields t ≤ r ≤ 3, contradicting the retained 4 ≤ t. The four remaining saved-table alternatives are [13,7,8,2,9], [13,7,8,11,18], [2,7,1,8,2], and [2,7,1,8,4]. No claim of actual occurrence is made for these remaining alternatives.

## Interfaces and provenance

The public arities are 0/0/0/8 for checked_rows, checked_widths, checked_initials, and numeric_after_four_no_excluded_I. The imported audit contains all four full examples and four fully qualified axiom queries. The reviewed application ledger covers 44 selected calls and 224 explicit operands; standard elaboration is not represented as native validation.

The four exact table pairs retain Direct386's combined 2076/17 source/data/API qualification. That prior review did not cover this new certificate. The historical EarlierFive receipt ce7a0620f9551239930c6e74097dee0aa5885f87 accepts the exact source 85a538837b8a211fca4c8a3357781cf8473a3860 and the reused generic rank transport; it does not admit this new module.

The Root build input d438d97080e18d11ae90ef6fdd51d1c7c1a44dff contains nodes, saved rows, source fragments and a provider pin. It does not contain all complete provider bodies. Those exact bodies are separately supplied in the independent input. Foundation and canonical provider were held as complete embedded bodies; no new standalone GET is claimed for them. Every complete embedded body was hash-verified against its pin.

## Preserved reviewer history

Two JavaScript wrapper parse errors occurred before their wrappers executed. They produced no comparison, source change or store mutation. Both diagnostics are retained. The failed wrapper requests themselves remain in the conversation record; the diagnostic files do not claim to be executable copies of those failed requests.

One actual reader comparison failed at check 103: the declaration reader treated the equation-style lookupKey definition as assignment-style and read the following lookup definition. The exact R0 checker, full failed report and execution record are retained. The narrow reader correction recognizes vertical-bar equation bodies within their own declaration block. Its exact forward/inverse fragments are saved. The selected comparison then passed once; there was no optional second successful run.

Source changes: 0. Audit changes: 0. Mathematical counterexamples: 0. Native failures claimed: 0. Native invocations: 0. Inverse recomputations: 0. Accepted rank proof replays: 0. Author comparison replays: 0.

## Independence

Reviewer387 authored a separate sole-child rank adapter and adjacent transport/native preparation. Reviewer387 did not author the selected Root41-node certificate, its four saved tables or their calculations. This review is independent of the selected source.

## Reproduction

REPRODUCE.mjs is an unexecuted, explicitly called source-review reproducer. It loads the exact complete input and selected checker and verifies the resulting report pin. It contains no native command or inverse implementation. The complete manifest records per-member custody, including embedded-body custody separately from individual Git readbacks.
