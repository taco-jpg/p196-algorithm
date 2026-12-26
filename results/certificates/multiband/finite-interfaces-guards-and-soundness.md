# Finite multiband interface cycles and ordinary soundness
**LEAN-VERIFIED.** Converts REPORT_215 section5 for arbitrary positive band count and supplied finite block cap.
The actual normalized-word palindrome test depends only on finite interface data; all runs may be set to length2 for the test.
An explicit duplicate-free state cover has size18^r*(sum_{j=0}^H19^j)^(r+1), contains every valid capped shape, and is injective after erasing run lengths.
All literal exterior, interface, and center trim choices have complete finite enumerations, with cap bounds derived from actual raw lengths.
Existing literal trimming edges are proved valid at every guarded length vector with the same signed increment.
All phases of all repeated laps satisfy the guards exactly when the initial lengths dominate the coordinatewise prefix-deficit reserves and every total drift is nonnegative.
Those reserves are the least initial vector; every band tends to infinity exactly when its coordinate drift is positive.
A finite shape-closed sequence of original literal edge witnesses gives the exact phase/lap lengths and every original ordinary step.
If its exact finite palindrome tests fail and its least-reserve initial template has a canonical realization, that ordinary orbit avoids palindromes after its first step forever.
The cap, actual closed edge sequence, safety tests and canonical realization remain explicit hypotheses; no concrete cycle or unconditional decimal witness is supplied.
Lean: `lean/P196/Bands/MultiBand/MultiBandSafety/`; registry: `lean/registry.d/bands/multi-band/multi-band-safety/MultiBandSafety.json`.
Proof map: [PaperMultiBandSafety.md](../../../reports/certificates/multiband/finite-interfaces-guards-and-soundness.md).
