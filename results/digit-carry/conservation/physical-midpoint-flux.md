# Physical midpoint flux and rec2 central returns
**LEAN-VERIFIED.** Converts the mathematical claims in `reports/boundaries/centre-flux/centre-boundary-flux.md`.
For every base b>=2 and canonical ordinary input, the weighted half-charge modulo b²−1 has the exact physical lower-boundary and midpoint sources in all four parity/overflow cases.
Every carry and output digit is obtained from actual schoolbook normalization; the changed midpoint under even-width overflow is included.
For the concrete decimal p8/m48 rec2 exterior, literal coefficients below a fixed cut determine both needed carry streams using the actual successor row, without centre lookahead.
Literal insertion of whole48-cell exterior periods before the returned central suffix implies charge return modulo99.
The actual overflow clock derives T=192k from a positive phase-closing return, and the total weighted boundary source is −54Q₀ modulo99.
The source's weighted sum of actual central digits/carries is divisible by9 for every such return, with arbitrary centre width and number of laps.
This is a necessary return constraint; no returned template, infinite orbit, centre-width exclusion, or decimal Lychrel number is constructed.
Lean: `lean/P196/DigitCarry/Flux/CentreBoundaryFlux/` (11 modules;52 registered endpoints).
Registry: `lean/registry.d/digit-carry/flux/centre-boundary-flux/CentreBoundaryFlux.json`; detailed scope: `reports/digit-carry/conservation/physical-midpoint-flux.md`.
