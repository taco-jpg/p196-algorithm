# Every accepted 6/12 certificate has strict overflow density below one half
**Label: LEAN-VERIFIED**
Source: `reports/certificates/return-guards/saturated-six-twelve-and-signed-cycles-paper.md`, section2, including the missing common fixed-cut construction.
For the unchanged original checker, acceptance with initial phase6 or12 implies `2*Gamma<P`.
The derived even phase period gives the exact integral bound `2*Gamma<=P-2` for both original overflow sums.
A uniform increase of every outer lower bound preserves all original checker clauses and ordinary realizability.
With `W=max_i|B_i|+2`, both fixed columns `W-1,W` lie inside the actual outer band at every ordinary time.
The exact phase-indexed orbit supplies all widths, columns and terminal carries; zero net band growth is allowed.
Existing saturated prefix accounting derives actual clock alternation, and a shift of at most one step aligns it to0/1.
The derived6/12 phases produce an actual finite strip of duration `2W`, contradicting the established bound `2W-1`.
No common-cut, freely chosen carry itinerary, gain recurrence or initial admissibility premise is added to the final theorem.
Scope includes arbitrary block widths, periods and nonmaximal trims; unsaturated or six-phase certificates and decimal Lychrel existence remain unclaimed.
Lean: `lean/P196/Periodic/ReturnConstraints/Saturated612/` (5 modules, 19 endpoints); registry: `lean/registry.d/periodic/return-constraints/saturated612/Saturated612.json`.
Details: `reports/certificates/return-guards/strict-six-twelve-overflow-bound.md`.
