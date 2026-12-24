# WordDFS7 contract scope intake

Actual run51682436639 passed its three stages without repair. Root review passed; independent actual review is pending. Producer 和 audit remain unchanged.

| Endpoint | Intended result | Required boundary |
|---|---|---|
| fixedBound_put | Assigned-prefix bound preservation | Old FixedBound plus the inserted digit bound; no suffix bound or base assumption. |
| dfsWordLeaves64_eq | Literal word-guard recursive DFS equality | Base2..32, initial ten frozen bounds, fixed-prefix bounds, legal frames; arbitrary fuel; no no-wrap assumption. |
| searchWordLeaves64_eq | Complete search equality including initial guard | Same explicit bounds; H=0 included; initial feasibility and Nat-subtraction fuel retained. |
| searchWordLeaves64_toNat | Exact natural-count remainder modulo UInt64.size | No no-wrap premise. A zero modular report alone does not imply zero natural leaves. |
| searchWordLeaves64_zero_iff_of_bound | Zero word report iff zero natural leaves | Explicit searchLeaves < UInt64.size plus all refinement premises; never infer no-wrap from the report. |
| searchWordLeaves64_ne_zero_of_concrete | Fitting concrete continuation forces nonzero report | H>=1, first/all-frame legality, PrefixFits, SAME X and all ConcreteStep transitions, explicit no-wrap. No leaf existence assumed. |
| zero_word_report_excludes_concrete | Zero report excludes the represented continuation class | H>=1, first/all-frame legality, no-wrap and exact zero report. Negates only existence of PrefixFits plus the H ConcreteStep continuation; no actual196 certificate. |

The complete original seven headers 和 explicit argument lists are retained in CONTRACT_SCOPE_INTAKE.json. The first-frame legal premise cannot replace the distinct initial frozen-cell bound. FixedBound restricts the assigned prefix; the suffix remains arbitrary. Zero-horizon refinement retains the initial feasibility test. Only the concrete nonzero/exclusion endpoints require H>=1.

No-wrap is explicit for zero equivalence 和 both concrete conclusions. The final existential exclusion concerns exactly PrefixFits plus the SAME H-step ConcreteStep continuation. The original196 edge remains OPEN.

The prior structural review is reused. Its dependency status labels are historical; released DFS source257dc991 supersedes historical282ec74e without changing the WordDFS source/audit. No new proof recreation, source edit, native invocation, network call, or remote mutation occurred. No repair is required.
