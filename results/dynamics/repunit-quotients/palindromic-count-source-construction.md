# Every palindromic-count X07 source and every guarded realization

**LEAN-VERIFIED.** Completes `repunit-quotient-eleven-step-exponent-doubling.md` Section 2 for every nonempty palindromic count list, without a block-count or counter bound.
The literal signed word, positive-part source, exact least-residue adjustment, canonical digits, guard, full width and genuine positive-difference exit are proved.
At `h=6+8*length(counts)+6*sum(counts)`, eleven ordinary additions reach `17039*(10^(2*h)-1)`; every term through the endpoint is nonpalindromic.
Every other bounded realization of the same signed differences has the same actual first sum and return, with no numeric transition assumed.
Every guarded realization has the actual doubling prefix, so its preceding history has at most one step and the preceding-return inequality is `2*(k-h)<=t+1`.
The actual next exit after either return excludes every guarded realization of this family; no indefinite renewal or decimal Lychrel existence is claimed.
Lean: `lean/P196/Dynamics/RepunitQuotients/PalindromicSources/` (9 modules); registry: `lean/registry.d/dynamics/repunit-quotients/palindromic-sources/RepunitQuotientPalindromicSources.json` (30 endpoints).
Proof map and exact nonrestart hypotheses: `reports/dynamics/repunit-quotients/palindromic-count-source-construction.md`.
