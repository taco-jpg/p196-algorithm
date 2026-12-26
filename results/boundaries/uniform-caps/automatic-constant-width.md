# Actual returned caps automatically have constant width

LEAN-VERIFIED. Complete accepted synthetic cap edges preserve their actual cap width.
Both padded operands have source length+1; both target borders together have length1.
The original accepted word equality therefore forces source and target lengths to agree.
The real two-cell collars cancel on both sides, covering left and right cap orientations.
Induction through the actual228 indexed edges supplies ConstantCapWidth with no extra premise.
The existing all-phase charge laws and finite Boolean-checker adapters are then reused unchanged.
Endpoints include returning_right_constant_width and returning_left_constant_width in N76UniformCapAccounting.
The single source module compiles and passes official Lean4.19 kernel replay with standard axioms only.
Canonical registry: [UniformCapAutomaticWidth.json](../../../lean/registry.d/boundaries/uniform-caps/uniform-cap-accounting/UniformCapAutomaticWidth.json); source: [AutomaticWidth.lean](../../../lean/P196/Boundaries/UniformCaps/UniformCapAccounting/AutomaticWidth.lean).
No charge law is reproved; no cap existence, First228 witness, exclusion or P196 decision is supplied.
