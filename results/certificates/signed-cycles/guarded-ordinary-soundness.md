# Complete guarded actual signed-cycle soundness
**Label: LEAN-VERIFIED**
Source: `reports/certificates/return-guards/saturated-six-twelve-and-signed-cycles-paper.md`, section4's previously paper-only wider cyclic criterion.
The finite checker uses the original complementary-phase states, eight independent padding counts, safety and all four displayed guards.
The guards derive nonnegative raw remainders, exact signed affine increments and preservation of both next-state lower bounds.
The existing whole-word reframing theorem supplies the actual ordinary integer transition.
For every supplied initial realization, the literal phase-indexed template and computed band lengths hold at every ordinary time.
Every iterate of its first successor is nonpalindromic, including time zero of that successor.
The unchanged original `Admissible0` realizes every allowed initial band pair and gives the complete conditional existence theorem.
`checkWithInitial` accepts exactly the full stated local and initial conditions; `wider_checker_sound` proves its soundness.
Every accepted original certificate embeds with the same states, period, bounds and admissibility.
No accepting instance, decimal Lychrel witness or extension beyond the source's complementary-phase padding format is claimed.
Lean: `lean/P196/Certificates/Returns/SignedCycleSoundness/` (5 modules, 21 endpoints); registry: `lean/registry.d/certificates/returns/signed-cycle-soundness/SignedCycleSoundness.json`.
Details: `reports/certificates/signed-cycles/guarded-ordinary-soundness.md`.
