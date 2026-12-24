# Applicability audit: protected rec0 front erosion versus the V3 source

## Outcome

No existing Lean-verified theorem was found that instantiates the historical PRO-R06-d-ac36 protected-front erosion claim for this V3 source. The cited source is explicitly PAPER PROOF, not LEAN-VERIFIED. Its robust closed-state membership and complete physical transition correspondence are essential hypotheses, not consequences of matching a few 88-step losses.

The actual V3 exterior does use the same rec0 phase data. Thus the historical claim is directly relevant, and the observed loss of one20-cell tile every88 steps is compatible with its rate. It is not currently an established Lean obstruction to every constant-clock V3 renewal. Reframing the interior cannot change the actual first off-lattice coefficient; a verified capture into the historical closed set would obstruct all interior-only repairs that preserve its clock and protected exterior.

## Inspected evidence

Frozen repository: f0226331937874c910faa84d6bf48c4f426e94a3, containing6387 Lean files below lean/P196. The read-only local catalog contains these plus22 current research modules. The audit searched the Lean source, baseline tree, current connected GitHub code results, registry scopes, and source-coverage reports.

Historical claim:
https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570922468

The owner explicitly states:
- 54,720 boundary states/orientation, encoding phase modulo8, fixed LSD position modulo20, first off-lattice coefficient, and its inward neighbor.
- Exact two-sided decimal normalization for both incoming carry bits.
- An edge retained only when the complete next two-coefficient boundary window is determined.
- Greatest closed subsets obtained by deleting every state with a missing or leaving edge.
- LEFT closed set27,736; RIGHT14,084.
- For captured trajectories,
  -98 <= 22*(left_T-left_0)+5*T <= 107,
  -53 <= 22*(right_T-right_0)-15*T <= 53.
- Recurrent LEFT displacement-20 and RIGHT+60 per88 steps.
- Discarded states are NOT physical exclusions.
- Changed clocks/bulks and exterior interaction remain open.

The claim's original announcement explicitly says comments only. The inspected baseline has no corresponding protected-front Lean module, checked state/potential table, registered endpoint, or linked Lean receipt. The unrelated calculation/new_structures/AC36 directory is a p12/m9 phase3 finite audit and must not be mistaken for this claim.

The current source-coverage records separately retain rec0 stationary-orbit exclusions as PAPER PROOF/COMPUTED:
- reports/PaperProofCoverage.md, MovingWallFormatAndWireNoGo row.
- reports/PaperProofRecentAudit.md, MovingWallFormatAndWireNoGo row.
- results/MovingWallFormatAndWireNoGo.md.
These do not automatically cover the stronger historical moving-front claim.

## Exact existing Lean facts that do apply

lean/P196/V3JunctionClosure/Phases.lean defines
B t = P8UniversalPump.cap (t mod8),
U t = P8UniversalPump.tile (t mod8),
growth t = 1-t%2.
background_reduce and background_periodic retain this literal background.

lean/P196/P8UniversalPump/Data.lean imports the existing N76AssemblyMod11 rootHeads/outerBands. phase_bounds gives |B|=39 and |U|=20. finite_phase_identities proves the complete finite normalization identities and carry resets. These establish the matching rec0 bulk, not capture of a defect front.

P8UniversalPump.Actual contains the complete ordinary successor semantics for any bounded centre with positive outer reserve. P8SharpShield.Prefix.prefixStep_sound preserves an actual finite prefix under both possible inward carries. P8SharpShield.Shield160.protected_frames and shield160 prove a finite160-step shield for reserve>=8. These are reusable physical source/clock/shield foundations, not an all-time erosion upper bound.

P8SharpShield.Lift.reference_return_lychrel remains conditional on a complete returned centre. Its existence does not contradict a captured-front obstruction: the obstruction applies only after the specific robust capture condition is proved.

## Nearby Lean obstructions that cannot be substituted

K1Finite/K1Stationary.lean proves k2_j0_acyclic, k2_j3_acyclic and the six analogous residue endpoints. Each is a finite graph property for a fixed first-defect column at x=119+j, residues j mod5 in{0,3}. The source and registry explicitly state that graph-to-actual-dynamics soundness is NOT formalized and that moving defect fronts are outside scope. These theorems cannot exclude the actual moving V3 front.

K1Twist.rec0_no_complement_all_d proves a row-mismatch condition for even total overflow. It does not identify the actual finite defect boundary or supply an erosion law.

MovingWall.P11WireNoGo.no_sustained_wire and P12WireNoGo.no_sustained_wire are genuine ordinary-orbit impossibilities, but their periodic9-wire clocks are00001110001 and100010001000. Neither is the rec0 clock10, and neither certificate can be transferred by name.

MultiCounterJunction.NoGo/NoGoRAA provide general physical graph/certificate infrastructure. No inspected registered instantiation supplies the rec0 closed set and potential required here.

PaperRegularNoReturn concerns its separate explicit W(10,r) digit family. It is not a rec0/V3 protected-front theorem.

## Missing applicability bridge

A sound specialization needs the following mathematical content; these are unresolved proof obligations, not additional assumed conclusions.

1. Define the actual first off-lattice position of each complete ordinary pairword relative to the exact imported rec0 rows, with the absolute position residue and phase fixed.
2. Prove the source reaches one of the historical robust closed boundary states while the required left rec0 neighborhood and inward two-cell window are physically present.
3. Bind each subsequent complete ordinary normalization to the historical labelled transition, using the actual inward carry. Both carry choices being permitted is an over-approximation; the actual transition still needs a theorem.
4. Verify the closed-state/potential certificate in Lean, or import an already verified exact certificate if its owner supplies one.
5. Telescope the checked edge inequalities while the clock and protected geometry remain valid. A finite nonnegative LSD index then contradicts the upper bound for T>(22*left_0+107)/5. Exterior contact ends the applicability interval; it is not a contradiction of ordinary continuation.

The quoted closure removes states with ANY missing branch. Hence failure of closed-set membership cannot itself be used to prune an actual trajectory: an actual carry history may follow a valid branch outside that universally closed subset.

## Interpretation of the new V3 computation

Runtime's actual LEFTtrim0 events at91,179,267 are spaced88 apart and each consumes one20-cell outer tile. With outer2 the candidate template loses equality at267; larger reserves continue the finite test. This matches the reported captured-front drift, but a finite trace does not prove robust capture or all-time state closure.

If capture is verified, changing correlated versus independent neutral/cap factorization, refunding internal neutral material, or moving a zero-time internal cut leaves the actual off-lattice front unchanged and cannot evade the physical erosion inequality. A changed exterior, changed clock, or actual exterior interaction is outside that conditional obstruction.

Present status: matching bulk is already Lean-established; source capture, historical finite certificate verification, and ordinary-to-certificate soundness remain missing. No new universal impossibility or P196 verdict is asserted.
