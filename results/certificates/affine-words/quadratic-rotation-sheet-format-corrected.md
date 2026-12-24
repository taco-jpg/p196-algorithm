# AgentX11QuadraticRotationSheets

<!-- organization:coverage start -->
> **Correction notice:** Original local edge theorem is refuted; its independent numerical replay is not thereby refuted. Evidence: [AUDIT_X11-X20](../../../reports/verification/historical-audits/2026-10-28/rotation-sheet-terminal-carry-correction.md), [AgentV05X11EndpointCarryCorrection](../edge-soundness/rotation-sheet-terminal-carry-correction.md).
<!-- organization:coverage end -->

> **Correction:** the historical conditional edge criterion omits the terminal-carry equation `C_p(q,n)=gamma`. The [independent X11 audit](../../../reports/verification/historical-audits/2026-10-28/rotation-sheet-terminal-carry-correction.md) gives the corrected condition and physical counterexamples to the uncorrected criterion. The original statements below remain as provenance; the finite replay is a separate claim.
**PAPER PROOF:** conditional sound all-time certificate FORMAT with quadratic irrational rotation sheets, independently phase-winding affine strips and conservative finite torus-cell checking; the general two-torus checker remains unimplemented.
**PAPER PROOF:** an exact golden-Beatty base-10 two-phase edge for every length q>=2, both endpoints nonpalindromic; NOT a closed cycle.
**COMPUTED controls:** 7,996 exact edge tests and four 88-step real-decimal comparisons with the exact one-circle cut transducer (116,403 to 116,495 interior coefficient comparisons).
**COMPUTED:** a 3,000-digit Beatty seed survives 20,000 genuine decimal steps with zero palindromes; GMP and independent schoolbook numerals agree at EVERY step; final length 11,271 digits.
**NOT LEAN-VERIFIED.** Neither a base-10 Lychrel number nor a proof for 196 is claimed; no all-time decimal template has closed.
Report: `reports/certificates/affine-words/quadratic-rotation-sheet-format-corrected.md`.
Reproduce: `calculation/certificates/rotation-sheets/golden-beatty-and-rooted-controls/README.md`; code and compact data in that directory.
