# REPORT_213: actual center itinerary and neutral representation obstruction

**LEAN-VERIFIED.** Exact completion of the missing parts of REPORT_213 §§5–7.
The four actual center normalizations with the specified complete carry words and boundary regrouping hold iff `(b,a,c,d)=(26,6,14,7)`; a concrete base-26 witness proves the converse.
This reuses `Agent213.center_rigidity` after deriving its equations from actual arithmetic.
The two specified transported columns force bases 11 and 17; their actual decimal outputs disagree with the prescribed ones.
Any representation by fixed blocks and nonneutral runs contains at most as many neutral symbols as its total fixed-block length.
Consequently no family containing at least `2n` neutral symbols admits such representations with a uniform fixed-block budget.
Scope: the specified itinerary and substitutions only; no obstruction to redesigned templates, no decimal Lychrel instance.
Lean: `lean/P196/Nondecimal/KnownFamilies/CarryItineraryRigidity/CenterItinerary.lean`, `lean/P196/Nondecimal/KnownFamilies/CarryItineraryRigidity/Representation.lean`.
Registry: `lean/registry.d/nondecimal/known-families/carry-itinerary-rigidity/KnownFamilyCarryItineraryRigidity.json`; complete section-level audit: `reports/verification/paper-coverage/legacy-statement-audit.md`.
