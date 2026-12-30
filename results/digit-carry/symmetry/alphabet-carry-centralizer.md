# AgentQ09CarryPortCentralizer

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperCarryCentralizer](../../../lean/registry.d/PaperCarryCentralizer.json). See the [statement-level coverage evidence](../../../reports/verification/paper-statement-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF, all bases b>=2**, for the full letterwise alphabet/carry automorphism group of the coefficient normalizer: exactly identity and (p,c,d,c') -> (2b-2-p,1-c,b-1-d,1-c').
**Necessary condition for decimal symmetry-twisted templates:** a complement-identified phase MUST carry a flipped boundary port, and therefore needs a regenerated physical carry-inverter seam; quotient closure with unchanged ports is invalid.
**NOT claimed:** a base-10 positive-growth cycle, a full-number complement conjugacy, an infinite decimal Lychrel orbit, or exclusion of restricted-language/context-dependent symmetries.
Complete elementary proof: `calculation/new_structures/digit-carry/alphabet-centralizer-and-rooted-rigidity/proof.md`.
Independent algebra and 20/40/80/160-cell carry-word checks: `calculation/new_structures/digit-carry/alphabet-centralizer-and-rooted-rigidity/classification.py`.
Independent ordinary big-integer base-9 and base-50 growing-cycle positive controls: `calculation/new_structures/digit-carry/alphabet-centralizer-and-rooted-rigidity/check.py`.
Run: `python3 calculation/new_structures/digit-carry/alphabet-centralizer-and-rooted-rigidity/classification.py && python3 calculation/new_structures/digit-carry/alphabet-centralizer-and-rooted-rigidity/check.py`.
