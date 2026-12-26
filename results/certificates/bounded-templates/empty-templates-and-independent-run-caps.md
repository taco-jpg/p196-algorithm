# Empty templates and fixed maximal-run caps
**LEAN-VERIFIED.** Converts [REPORT_201](../../../reports/certificates/bounded-templates/decidability-paper.md) Theorems 201.5a and 201.8.
For all 16 allowed phases and every trim, an all-empty finite-block state cannot return to another all-empty state.
Every certificate accepted by the unchanged original checker therefore has a nonempty B, A or C at some phase, for every period and threshold.
The cap uses the unique actual maximal-run decomposition and retains every run symbol while replacing its length by min(length,K).
For every K>=2, canonical positive all-5 decimal integers of widths K and K+1 realize the symmetric pair words 10^K and 10^(K+1).
Their capped inputs coincide, and actual decimal normalization gives 0 1^(n-1) 1 with its final overflow digit.
Their actual ordinary successors have pair words 1 2^(n-1) 1, whose capped middle lengths are K-1 and K.
The capped successors differ both as complete run descriptions and as expanded words; no exact deterministic cap quotient exists on all positive integers.
Both explicit ordinary integers have a palindrome at orbit step 2, proved through the original ordinary-step bridge.
No undecidability, arbitrary-template exclusion, infinite nonpalindromic orbit or 196 conclusion is claimed.
Lean: `lean/P196/Certificates/Returns/TemplateCaps/`; registry: `lean/registry.d/certificates/returns/template-caps/TemplateCaps.json`.
Coverage and semantics: [PaperTemplateCaps.md](../../../reports/certificates/bounded-templates/empty-templates-and-independent-run-caps.md).
