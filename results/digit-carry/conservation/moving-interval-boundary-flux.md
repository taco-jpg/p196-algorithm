# Physical moving-corridor carry flux

**LEAN-VERIFIED.** All bases `b>=2`, every positive ordinary reverse-add seed, arbitrary finite intervals 和 arbitrary periods.
- Exact integer carry conservation includes both independently moving cuts, with all entering/leaving mass terms.
- The final theorem uses canonical digits of `Agent120.Neutral.orbit`; it assumes no independent carry fields or scalar recurrence.
- A literal translated corridor return forces its weighted boundary flux to be divisible by every common divisor of `b-1` 和 `2^period-1`.
- Decimal period 76: the necessary divisor is 3. This does not assert existence of a returned corridor.
- Kernel-checked `19 -> 110` demonstrates that deleting the moving-cut terms can give a false residue.
- This formalizes 和 extends the existing fixed-interval flux method; it is not a new discovery of the mod-9 law.
- No decimal Lychrel witness or conjecture resolution is claimed.
- Proofs: `lean/P196/DigitCarry/Flux/MovingCorridorFlux/`; registry: `lean/registry.d/digit-carry/flux/moving-corridor-flux/MovingCorridorFlux.json`.
- [Statement, provenance 和 verification](../../../reports/digit-carry/conservation/moving-interval-boundary-flux.md).
