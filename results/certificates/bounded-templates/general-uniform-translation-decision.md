# Exact finite decision for general uniform-translation templates

**LEAN-VERIFIED.** Completes [REPORT_201](../../../reports/certificates/bounded-templates/decidability-paper.md), Theorem201.6, for every r>=1, B>=0, H>=1 and D>=0.
The literal mirrored templates retain all0..18 coefficients, bounded fixed blocks, every independent positive run, symmetric/even centers and positive exteriors.
Actual carry normalization gives a fixed affine segment list, including terminal overflow and zero-length tails, with the exact source width balance.
Verified arithmetic formulas decide actual uniform translation and next-output nonpalindromicity on their entire guarded orthants, with both directions proved.
Complete duplicate-free template enumeration has N=19^r*(sum_{a=0}^B19^a)^(r+2) entries, and the exact tested graph has at most E=N^2*(2D+1)^r edges.
The verified closed-walk theorem gives exactly L=((E+1)*max(1,D))^(E+1) for nonnegative nonzero and all-positive displacement.
The literal accumulated-drift/reset graph has exactly N^2*(L+1)*(2*D*L+1)^r vertices, with complete actual cycle/short-walk equivalence.
Its executable Boolean decision is true iff an infinite ordinary positive orbit exists within this precise uniformly safe translation class, and false iff none does.
The all-positive mode is equivalently an ordinary class orbit whose every independent counter tends to infinity; both converses use proved increasing-pair arguments.
Every successful walk repeats from exact common counters H+D*period and yields a nonpalindromic first-successor seed; no successful instance, informal bounded-run completeness or conclusion about196 is asserted.
All17 modules and59 endpoints passed kernel replay and axiom audit; Lean: `lean/P196/Certificates/Returns/UniformTemplates/`; registry: `lean/registry.d/certificates/returns/uniform-templates/UniformTemplates.json`; [coverage](../../../reports/certificates/bounded-templates/general-uniform-translation-decision.md).
