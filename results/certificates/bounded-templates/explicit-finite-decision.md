# Explicit finite decision for bounded original templates

**LEAN-VERIFIED.** Converts [REPORT_201](../../../reports/certificates/bounded-templates/decidability-paper.md) Theorem201.5 and its conditional ordinary-integer consequence.
For every cap b>=0, an original accepted bounded-block certificate exists iff the actual finite graph has a nonempty closed walk with nonnegative total gains and period at most L_b.
The exact bound is L_b=((E_b+1)*(2b+2))^(E_b+1), with the original E_b=N_b*(b+3)^4 and N_b=16*S_b^3.
The original checker accepts reconstructed thresholds starting at 2+(2b+2)*L_b in both coordinates and staying in [2,2+2*(2b+2)*L_b].
The reconstruction preserves the selected walk's period, states, literal trims, raw carry/fold semantics and original StepPal safety test.
The literal accumulated-drift graph has exactly N_b^2*(L_b+1)*(2*(2b+2)*L_b+1)^2 duplicate-free vertices.
Advance edges retain the exact clock and signed gains; accepting reset edges are proved equivalent to bounded nonnegative original returns.
Every augmented cycle contains a reset; a proved vertex-count cycle cutoff makes the actual finite closed-walk enumeration complete.
The executable Boolean boundedDecision is true exactly when such an original checked certificate exists, and false exactly when none exists at that cap.
A positive answer implies an ordinary positive integer with no palindromic iterate through the unchanged checker; no accepting instance, practical enumeration claim, 201.6 extension or conclusion about196 is asserted.
Lean: `lean/P196/Certificates/Returns/TemplateDecision/`; registry: `lean/registry.d/certificates/returns/template-decision/TemplateDecision.json`; [coverage](../../../reports/certificates/bounded-templates/explicit-finite-decision.md).
