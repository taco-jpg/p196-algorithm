# Mixed carries are necessary for nonconstant returning bulks
**LEAN-VERIFIED.** Converts [REPORT_204](../../../reports/periodic/bulk/exact-maps-and-obstructions-paper.md) Theorem 5 and its quantitative consequence.
Every nonconstant cyclic bulk return with a no-overflow phase has a phase containing both a coefficient below nine and one above nine.
The return may rotate or reflect the word; the theorem has no spatial-period bound and permits any finite clock itinerary.
Exact schoolbook carry equations and cyclic bit streams derive spatially uniform carries from the absence of low/high mixing.
The actual adjacent differences double at no-overflow and add neighboring differences at overflow.
Return transport and common-divisor amplification prove the obstruction; no abstract recurrence or gcd conclusion is assumed.
A quantified 2^r divisor law gives constant output after twenty steps, using the actual ordinary clock to derive a no-overflow in each four-step block.
Canonical positive integer inputs supply that clock; the exact persistent-bulk equations remain explicit hypotheses.
The ordinary return convenience corollary assumes duration at least four. No finite embedding, moving-interface replacement, constant-piece bound, or Lychrel certificate is claimed.
Lean: `lean/P196/Periodic/Bulk/MixedCarries/`; 5 modules; 18 endpoints in `lean/registry.d/periodic/bulk/mixed-carries/MixedCarries.json`.
