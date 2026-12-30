# Paper-proof source inventory and conversion coverage

Current complete source queue: [central formalization backlog](../../docs/FORMALIZATION_BACKLOG.md). The baseline counts below remain historical; the original statement assessments are preserved and later reviewed sources are appended.

Baseline: `9959500fc224934d808725feff52f5175b6bdf1d`. Snapshot: 479 result notes; 292 contain the literal label `PAPER PROOF`; 382 Markdown reports; 310 existing registered Lean projects. These are file counts, not counts of distinct proved theorems.

This is an inventory of labeled result notes and report sources, not a declaration that all paper proofs have been formalized. A single note may mix proved reductions, finite computations, open obligations, and stale statements. A matching project name or text reference is not proof of semantic coverage. Original notes are preserved.

Newly formalized subsets below have their exact scope and theorem endpoints in the corresponding `lean/registry.d/Paper*.json` fragment. Status refers only to that explicit subset. Rows marked **Unmapped** require theorem-by-theorem comparison and formalization; they must not be counted as verified.

## Registered conversion bundles

The following bundles contain exact registered statements, not counts of independent major theorems. Every listed source retains the scope described in its registry fragment. They include constructive ordinary-orbit results, actual carry-to-integer bridges, necessary-condition obstructions, and complete finite bulk classifications; they do not constitute a decimal Lychrel existence proof.

| Bundle and exact endpoint registry | Lean modules | Registered endpoints |
|---|---:|---:|
| [Paper213](../../lean/registry.d/Paper213.json) | 2 | 16 |
| [PaperAdjacentCounts](../../lean/registry.d/PaperAdjacentCounts.json) | 7 | 24 |
| [PaperAdjacentOnes](../../lean/registry.d/PaperAdjacentOnes.json) | 16 | 22 |
| [PaperAdjacentTransferCounts](../../lean/registry.d/PaperAdjacentTransferCounts.json) | 15 | 28 |
| [PaperAffineDynamics](../../lean/registry.d/PaperAffineDynamics.json) | 8 | 37 |
| [PaperAffineRuns](../../lean/registry.d/PaperAffineRuns.json) | 6 | 15 |
| [PaperBulkArithmetic](../../lean/registry.d/PaperBulkArithmetic.json) | 8 | 44 |
| [PaperBulkExamples](../../lean/registry.d/PaperBulkExamples.json) | 5 | 25 |
| [PaperBulkFixedPoints](../../lean/registry.d/PaperBulkFixedPoints.json) | 1 | 11 |
| [PaperCarryBaseChange](../../lean/registry.d/PaperCarryBaseChange.json) | 1 | 17 |
| [PaperCarryCentralizer](../../lean/registry.d/PaperCarryCentralizer.json) | 4 | 20 |
| [PaperChargeSaturation](../../lean/registry.d/PaperChargeSaturation.json) | 3 | 11 |
| [PaperEvenProfiles](../../lean/registry.d/PaperEvenProfiles.json) | 2 | 25 |
| [PaperExtremeIsolation](../../lean/registry.d/PaperExtremeIsolation.json) | 1 | 9 |
| [PaperExtremeRoots](../../lean/registry.d/PaperExtremeRoots.json) | 3 | 11 |
| [PaperForcedOverflow](../../lean/registry.d/PaperForcedOverflow.json) | 22 | 37 |
| [PaperIsolatedInterfaces](../../lean/registry.d/PaperIsolatedInterfaces.json) | 7 | 27 |
| [PaperLeastCyclePeriods](../../lean/registry.d/PaperLeastCyclePeriods.json) | 5 | 27 |
| [PaperLength](../../lean/registry.d/PaperLength.json) | 2 | 17 |
| [PaperLowCenters](../../lean/registry.d/PaperLowCenters.json) | 4 | 28 |
| [PaperMixedCarries](../../lean/registry.d/PaperMixedCarries.json) | 5 | 18 |
| [PaperMod11](../../lean/registry.d/PaperMod11.json) | 3 | 18 |
| [PaperMultiBand](../../lean/registry.d/PaperMultiBand.json) | 16 | 45 |
| [PaperPermutationReturns](../../lean/registry.d/PaperPermutationReturns.json) | 5 | 24 |
| [PaperPureProfiles](../../lean/registry.d/PaperPureProfiles.json) | 8 | 37 |
| [PaperRegularFamily](../../lean/registry.d/PaperRegularFamily.json) | 8 | 51 |
| [PaperRegularNoReturn](../../lean/registry.d/PaperRegularNoReturn.json) | 7 | 24 |
| [PaperRepeated101100Exterior](../../lean/registry.d/PaperRepeated101100Exterior.json) | 8 | 24 |
| [PaperRepeated101100](../../lean/registry.d/PaperRepeated101100.json) | 6 | 23 |
| [PaperRootRun](../../lean/registry.d/PaperRootRun.json) | 3 | 16 |
| [PaperRootedSymmetry](../../lean/registry.d/PaperRootedSymmetry.json) | 4 | 25 |
| [PaperRunRewrite](../../lean/registry.d/PaperRunRewrite.json) | 8 | 33 |
| [PaperScalarCarryModuli](../../lean/registry.d/PaperScalarCarryModuli.json) | 4 | 19 |
| [PaperSuffixBudgets](../../lean/registry.d/PaperSuffixBudgets.json) | 6 | 25 |
| [PaperThreeRun](../../lean/registry.d/PaperThreeRun.json) | 10 | 50 |
| [PaperTripleOnes](../../lean/registry.d/PaperTripleOnes.json) | 5 | 17 |
| [PaperTwoCell](../../lean/registry.d/PaperTwoCell.json) | 2 | 28 |
| [PaperUniformCycles](../../lean/registry.d/PaperUniformCycles.json) | 2 | 14 |
| [PaperX07NextExit](../../lean/registry.d/PaperX07NextExit.json) | 4 | 12 |
| [PaperX07PalindromicSources](../../lean/registry.d/PaperX07PalindromicSources.json) | 9 | 30 |
| [PaperX07Predecessors](../../lean/registry.d/PaperX07Predecessors.json) | 23 | 28 |
| [PaperX07Renewal](../../lean/registry.d/PaperX07Renewal.json) | 6 | 20 |
| [PaperX07Rigidity](../../lean/registry.d/PaperX07Rigidity.json) | 15 | 22 |
| [PaperX07SecondDivisors](../../lean/registry.d/PaperX07SecondDivisors.json) | 8 | 16 |
| [PaperX07ShortReturns](../../lean/registry.d/PaperX07ShortReturns.json) | 3 | 14 |
| [PaperZeroPartnerReset](../../lean/registry.d/PaperZeroPartnerReset.json) | 2 | 8 |
| [PaperParametricRoot](../../lean/registry.d/PaperParametricRoot.json) | 6 | 20 |
| [PaperInterfaceSymmetry](../../lean/registry.d/PaperInterfaceSymmetry.json) | 6 | 23 |
| [PaperCyclicMinima](../../lean/registry.d/PaperCyclicMinima.json) | 4 | 19 |
| [PaperBulkLinearCharges](../../lean/registry.d/PaperBulkLinearCharges.json) | 10 | 39 |
| [PaperInterfaceGrowth](../../lean/registry.d/PaperInterfaceGrowth.json) | 7 | 34 |
| [PaperParametricTwoColumns](../../lean/registry.d/PaperParametricTwoColumns.json) | 6 | 18 |
| [PaperInterfaceDictionary](../../lean/registry.d/PaperInterfaceDictionary.json) | 9 | 51 |
| [PaperMultiBandSafety](../../lean/registry.d/PaperMultiBandSafety.json) | 8 | 33 |
| [PaperIndependentPhases](../../lean/registry.d/PaperIndependentPhases.json) | 4 | 23 |
| [PaperAdjacentModuli](../../lean/registry.d/PaperAdjacentModuli.json) | 3 | 22 |
| [PaperIntervalPreimage](../../lean/registry.d/PaperIntervalPreimage.json) | 6 | 26 |
| [PaperSpatialWeightsMod198](../../lean/registry.d/PaperSpatialWeightsMod198.json) | 32 | 50 |
| [PaperFiniteArithmetic](../../lean/registry.d/PaperFiniteArithmetic.json) | 7 | 35 |
| [PaperSignedPadding](../../lean/registry.d/PaperSignedPadding.json) | 9 | 66 |
| [PaperTemplateCaps](../../lean/registry.d/PaperTemplateCaps.json) | 5 | 31 |
| [PaperSaturated612](../../lean/registry.d/PaperSaturated612.json) | 5 | 19 |
| [PaperPhaseCarryCovariance](../../lean/registry.d/PaperPhaseCarryCovariance.json) | 7 | 37 |
| [PaperBoundedTemplateGraph](../../lean/registry.d/PaperBoundedTemplateGraph.json) | 6 | 40 |
| [PaperSignedCycleSoundness](../../lean/registry.d/PaperSignedCycleSoundness.json) | 5 | 21 |
| [PaperPeriodTwoBound](../../lean/registry.d/PaperPeriodTwoBound.json) | 9 | 47 |
| [PaperSealFamilies](../../lean/registry.d/PaperSealFamilies.json) | 9 | 53 |
| [PaperCentreBoundaryFlux](../../lean/registry.d/PaperCentreBoundaryFlux.json) | 11 | 52 |
| [PaperRootFactorBasis](../../lean/registry.d/PaperRootFactorBasis.json) | 8 | 37 |
| [PaperClosedWalkBound](../../lean/registry.d/PaperClosedWalkBound.json) | 13 | 23 |
| [PaperFourStepCentreSource](../../lean/registry.d/PaperFourStepCentreSource.json) | 3 | 15 |
| [PaperPeriodicCarry](../../lean/registry.d/PaperPeriodicCarry.json) | 5 | 30 |
| [PaperTemplateDecision](../../lean/registry.d/PaperTemplateDecision.json) | 6 | 32 |
| [PaperCentreAbstraction](../../lean/registry.d/PaperCentreAbstraction.json) | 7 | 29 |
| [PaperPairSourceClosure](../../lean/registry.d/PaperPairSourceClosure.json) | 8 | 40 |
| [PaperCompanionRuns](../../lean/registry.d/PaperCompanionRuns.json) | 8 | 31 |
| [PaperPhysical101](../../lean/registry.d/PaperPhysical101.json) | 15 | 70 |
| [PaperSaturatedReturn](../../lean/registry.d/PaperSaturatedReturn.json) | 5 | 32 |
| [PaperUniformTemplates](../../lean/registry.d/PaperUniformTemplates.json) | 17 | 59 |
| [PaperCentreEndpoints](../../lean/registry.d/PaperCentreEndpoints.json) | 10 | 61 |
| [PaperBandBudgets](../../lean/registry.d/PaperBandBudgets.json) | 10 | 58 |
| [PaperTwoEndedBoundary](../../lean/registry.d/PaperTwoEndedBoundary.json) | 8 | 56 |
| [PaperSharpReserves](../../lean/registry.d/PaperSharpReserves.json) | 10 | 53 |
| **Total** | **609** | **2477** |

For the original 20 legacy reports, consult [PaperProofLegacyAudit](legacy-statement-audit.md). Recent source-level coverage and important corrections are in [PaperProofRecentAudit](recent-statement-audit.md). The X07 constructive doubling theorem has a detailed [proof map](../dynamics/repunit-quotients/eleven-addition-doubling-formalization.md); the shortest constructed return family has a separate [three-addition proof map](../dynamics/repunit-quotients/three-addition-return-construction.md). A [33-note automaton-family audit](automaton-statement-audit.md) records confirmed partial overlaps and exact remaining bridges.

## Sources with known corrections

- `AgentX11QuadraticRotationSheets`: the original edge check omitted the final carry condition. Use `AgentV05X11EndpointCarryCorrection` and `reports/audit_2026-10-28/AUDIT_X11-X20.md`; do not port the original unsound checker.
- `AgentY13FirstExitRepunitRigidity`: use the repaired current report. The older broad repunit-interval claim is refuted by `reports/synthesis_2026-10-31/Y13_CORRECTION.md`; the current claim is about actual X07 exits.
- `AgentY13X07Renewal`: the full eleven-addition doubling existence theorem for every even `h >= 42`, including actual guarded input construction, the first exit, exact numeric endpoint and nonpalindromicity through both endpoints, is formalized in `PaperX07Renewal`. Its universal three-addition rigidity, necessary palindromic inner-word condition and shortest-return minimality are separately formalized in `PaperX07Rigidity`; public hypotheses concern the actual guards and ordinary orbit. The repaired FirstExit report's constructive family is formalized in `PaperX07ShortReturns`, and its stronger unrestricted first/second-sum divisor census in `PaperX07SecondDivisors`. PaperX07NextExit proves the exact next-exit chain after every shortest return and excludes a second three-addition return there. PaperX07Predecessors completes the actual four-pair predecessor bridge, symbolic inverse completeness, depth-two and depth-thirteen exclusions, preceding-return length bounds, and both next-exit nonrestart obstructions in Sections 6–7. PaperX07PalindromicSources completes every nonempty palindromic count-list source and every bounded alternative realization of its signed word, with canonical guard, actual first exit, eleven additions, full palindrome avoidance, and the full-family predecessor/nonrestart consequences.
- `AgentX28BinaryGaugeAvalanche20k`: the exact coboundary formula is formalized; when k=1 the correction vanishes regardless of carry changes, so the prose iff requires k>1.
- `AgentR33P12Mod11ParityCorrection`: even symmetric centres have zero alternating charge; applying an odd-centre filter to them is invalid.

## Labeled result notes

| Source | Formalization status | Pre-existing registry reference hints |
|---|---|---|
| [AC46UniversalShortCentreNoReturn](../../results/obstructions/finite-centres/universal-short-centre-120-step-no-return.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent10F2G01InfiniteFamily](../../results/nondecimal/period-two-exteriors/period-two-overflow-01-infinite-exterior-family.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent10F2G01LinearDecision](../../results/nondecimal/period-two-exteriors/period-two-overflow-01-linear-state-decision.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent10F2G01Mod3](../../results/nondecimal/period-two-exteriors/period-two-overflow-01-mod-three-obstruction.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent10F2OddBaseG01](../../results/nondecimal/period-two-exteriors/period-two-overflow-01-odd-base-obstruction.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent10G01SharpWidth](../../results/nondecimal/period-two-exteriors/period-two-overflow-01-sharp-width.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent11E2P48M4Charge](../../results/digit-carry/modular-charges/period-48-alternating-overflow-mod-nine-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent12AdjacentOnesFamilyNoGo](../../results/obstructions/overflow-schedules/repeated-adjacent-overflows-exterior-exclusion.md) | All-r,k six-column and reachable-cycle exclusion converted by PaperAdjacentOnes, including source partner-digit quotient completion and the exact carry-to-graph bridge. PaperAdjacentCounts completes the exact 2^k root-history count at r=3 and zero otherwise, with full carry multiplicities, source construction/extraction and round trips. | None detected by exact-name search. |
| [Agent12FifthColumnAllK](../../results/obstructions/overflow-schedules/repeated-11000-fifth-column-obstruction.md) | Complete arbitrary-k fifth-column history count and trace formula: PaperAdjacentTransferCounts. Exact count is zero for odd k and 2*6^(k/2) for positive even k. Eight distinct recurrent local realizations derive the 3-by-3 matrix and its characteristic polynomial. Literal source and actual-TStep histories are counted with exact round trips; five-column prefixes exist exactly for even k. Separate full-graph/SCC census totals are not claimed. | None detected by exact-name search. |
| [Agent12ForbiddenNecklaces32](../../results/automata/root-languages/forbidden-cyclic-factors-necklaces-to32.md) | All-period cyclic exclusions of 1101/11001, including period-boundary factors: PaperRootRun. Separate finite necklace census is not formalized. | None detected by exact-name search. |
| [Agent12FourthColumnAllK](../../results/obstructions/overflow-schedules/repeated-11000-fourth-column-transfer.md) | Complete arbitrary-k fourth-column history count and trace formula: PaperAdjacentTransferCounts. Literal carry histories, exact temporal splitting/gluing, 80 distinct recurrent edges, derived 8-by-8 weights, characteristic polynomial, duplicate-free enumeration and source/TStep packing bridges are verified. The closed formula uses the exact integer sequence T_0=2,T_1=8,T_(k+2)=8T_(k+1)+24T_k. Transient/SCC census totals and a real-radical library formalization remain outside scope. | None detected by exact-name search. |
| [Agent12RootFactorBasis](../../results/automata/root-languages/complete-decimal-forbidden-factor-basis.md) | **Complete mathematical factor-basis theorem:** actual open root paths on coefficients0..18 have exactly the13 source substring-minimal dead words, and every arbitrary-length dead word contains one. Exact42-state reachability,8 killing edges,21-node acyclic core and derived length bound; every proper factor is live. Actual cyclic root columns avoid all13, including wraparound. | [Exact registry](../../lean/registry.d/PaperRootFactorBasis.json); [proof map](../dynamics/root-factorization/open-root-thirteen-word-factor-basis.md). Separate Aho/necklace numerical census is outside scope. |
| [Agent12RootRunObstruction](../../results/obstructions/root-schedules/two-overflows-zero-run-bound.md) | Mathematical theorem, fixed-schedule corollary and sharp base-16 column: PaperRootRun. Separate full-SCC and finite-count controls are not claimed. | None detected by exact-name search. |
| [Agent12SixthColumnNoGoAllK](../../results/obstructions/overflow-schedules/repeated-11000-sixth-column-obstruction.md) | Full unbounded-k six-column impossibility and reachable-cycle consequence converted by PaperAdjacentOnes, using complete actual transfer enumeration and checked rank certificates. Finite census totals remain separate. | None detected by exact-name search. |
| [Agent12ThreeColumnAllK](../../results/obstructions/overflow-schedules/repeated-11000-three-column-rigidity.md) | Complete all-k theorem: PaperAdjacentOnes derives the first-three patterns; PaperAdjacentCounts proves bidirectional temporal splitting/gluing, exhaustive injective bit encodings, and the exact duplicate-free 4^k complete carry-history count, with both source-model bridges. | None detected by exact-name search. |
| [Agent12TripleOnesRoot](../../results/obstructions/overflow-schedules/repeated-triple-overflow-root-obstruction.md) | Full arbitrary-run, arbitrary-repetition canonical-root classification and exact time-rooted carry-history count: PaperTripleOnes. Both directions use the existing TStep and CanonicalRootColumn relations; precisely 4^k histories for r=4, zero otherwise. Higher-column SCC and finite-control counts remain separate. | None detected by exact-name search. |
| [Agent13TernaryNeutralClosure](../../results/automata/ternary-centres/ternary-automatic-centre-neutral-case.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent13TernaryOverflowObstruction](../../results/automata/ternary-centres/ternary-automatic-centre-overflow-obstruction.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent13TernaryP8PhaseReturn](../../results/automata/ternary-centres/ternary-automatic-centre-eight-step-return-obstruction.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent13TernaryP8Rotation](../../results/automata/ternary-centres/ternary-automatic-centre-complementary-rotation-obstruction.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent14ChargeSaturation](../../results/boundaries/complement-compatibility/complemented-centre-modular-feasibility.md) | Modular-feasibility proof converted by PaperChargeSaturation: explicit surjectivity and literal legal mirrored words at every half-width >=3, with exact three charges. No ordinary transition or finite-control census claim. | None detected by exact-name search. |
| [Agent14ComplementTwist](../../results/boundaries/complement-compatibility/parity-preserving-complement-return-obstruction.md) | Confirmed partial existing coverage: K1Twist all-positive-advance row-mismatch theorems and tables. Physical centre-to-row alignment remains; see PaperProofAutomatonAudit. | None detected by exact-name search. |
| [Agent14OneCarryFlipRigidity](../../results/periodic/carry-rigidity/p8-m20-one-flip-carry-rigidity.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent14P8FixedCarryRigidity](../../results/periodic/carry-rigidity/p8-fixed-carry-base-rigidity.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent14ParityFlip](../../results/boundaries/complement-compatibility/parity-changing-centre-complement-classification.md) | Confirmed partial existing coverage: K1Twist finite odd-overflow coefficient tables. All-advance odd-parity reduction, carry glides and physical alignment remain; see PaperProofAutomatonAudit. | None detected by exact-name search. |
| [Agent16DiagonalInteriorDead](../../results/obstructions/overflow-schedules/power-of-two-diagonal-cut-no-edge-family.md) | **Audited open:** no complete statement-level match confirmed. See PaperProofAutomatonAudit for exact supporting lemmas, model differences and missing bridges. | None detected by exact-name search. |
| [Agent16F2Base4RootClassification](../../results/nondecimal/rooted-exterior-schedules/overflow-101100-root-classification.md) | Complete primitive six-step root theorem as the k=1 specialization of PaperRepeated101100: exactly four carry histories in each of bases 4,5,6, none otherwise, every cyclic phase and all printed coefficient trajectories. No spatial SCC conclusion is inferred. | None detected by exact-name search. |
| [Agent16F2ExactIntervalPreimage](../../results/automata/exterior-position/integer-interval-backward-feasibility.md) | **Complete mathematical algorithm theorem:** PaperIntervalPreimage proves the exact six affine inverse pieces, integer-union normalization, every temporal suffix iff a full binary-carry trajectory, emptiness iff no relaxed path, and the original LocalStep/TStep/PositionEdge bridges for every base and temporal length. Unused nonoverflow partner values are unrestricted. Source experiments and cyclic SCC claims are excluded. | [PaperIntervalPreimage](../../lean/registry.d/PaperIntervalPreimage.json) |
| [Agent16F2FixedBase4AllBase](../../results/nondecimal/rooted-exterior-schedules/overflow-101100-reachable-scc-classification.md) | Mathematical all-base reachable periodic exterior iff base4 is the k=1 specialization of PaperRepeated101100Exterior, at every phase. A genuine nine-edge reaching path and loop are checked. Computed957-state/1012-edge totals, four-SCC/depth census and unrelated numerical controls are not claimed. | None detected by exact-name search. |
| [Agent16F2ParametricRootFamily](../../results/nondecimal/rooted-exterior-schedules/power-of-two-overflow-root-family.md) | Complete all-r, all-base, all-phase theorem: PaperParametricRoot. Exact allowed base intervals, four distinct exhaustive whole carry histories, arbitrary binary zero-run converse bounds, forced middle reset, and original canonical-column bridges preserving every coefficient and specified carry. Higher spatial columns, SCCs, and independent numerical-control census remain separate. | None detected by exact-name search. |
| [Agent16F2Repeated101100](../../results/nondecimal/rooted-exterior-schedules/repeated-overflow-101100-root-histories.md) | Complete all-base, all-positive-repetition and arbitrary cyclic-phase root classification: PaperRepeated101100. Exactly 4^k full carry histories in bases 4,5,6 and zero otherwise; six-periodic coefficients are derived, and both directions use the original canonical-root TStep column. No higher spatial column or finite numerical-control census is claimed. | None detected by exact-name search. |
| [Agent16F2RepeatedSecondNoGo](../../results/nondecimal/rooted-exterior-schedules/repeated-overflow-101100-spatial-cycle-classification.md) | Complete all-base/all-k/all-phase reachable spatial-cycle iff base4: PaperRepeated101100Exterior. Derived actual two-column transfers, complete kernel-checked rank certificates exclude bases5/6; the literal nine-edge root-to-loop witness gives sufficiency at every repetition/rotation. Bidirectional original TStep prefix bridges preserve high carries. Full numerical graph/SCC census and unrelated controls remain separate. | None detected by exact-name search. |
| [Agent16F2TwoColumnFamily](../../results/nondecimal/rooted-exterior-schedules/power-of-two-overflow-two-column-paths.md) | Complete all-r explicit family: PaperParametricTwoColumns supplies both literal coefficient words, full high-carry lists, every exact temporal update and wrap, two source PositionEdges, and a width-two original TStep prefix preserving all coefficients/carries. A duplicate-free four-element ActualPrefix list proves distinctness at the two actual high ports. No exhaustion of other width-two paths, later spatial depth, SCC, or ordinary infinite orbit is claimed. | None detected by exact-name search. |
| [Agent16F2ZeroPartnerReset](../../results/automata/exterior-position/zero-partner-reset-and-no-carry-barrier.md) | Reset, every-q threshold and sharp witnesses against existing TStep: PaperZeroPartnerReset. No all-r reachability/exhaustiveness claim. | None detected by exact-name search. |
| [Agent19FiniteCorePumping](../../results/certificates/finite-core/finite-core-mirrored-lattice-pumping.md) | Confirmed partial existing coverage: MovingWall and MultiCounterJunction carry, block-pumping, ordinary-step and cycle theorems. Adapter for this exact finite-core checker remains; see PaperProofAutomatonAudit. | None detected by exact-name search. |
| [Agent19SharpCycleBudget](../../results/certificates/finite-core/finite-core-cycle-sharp-starting-gap.md) | Confirmed partial existing coverage: Agent205.CyclicGuards exact source-prefix reserve and all-lap propagation. Congruence-class rounding and finite-core checker adapter remain; see PaperProofAutomatonAudit. | None detected by exact-name search. |
| [Agent1P8Ref80Lift](../../results/certificates/finite-core/p8-reference-width-conditional-all-time-lift.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3BulkLinearCharges](../../results/digit-carry/covariance/bulk-linear-charges.md) | Complete universal classification: PaperBulkLinearCharges. Formal independent-carry iff, geometric seed conditions, exact duplicate-free parity/gcd count, actual cyclic TStep multipliers and arbitrary itineraries, 99-class decimal CRT interpretation, every classified rec2 zero charge, and the modular 192-step return constraint. Physical carry-correlation classification and finite-centre boundary claims remain outside the source theorem. | None detected by exact-name search. |
| [Agent3CentreBoundaryFlux](../../results/boundaries/centre-flux/centre-boundary-flux.md) | **Complete stated theorem scope:** PaperCentreBoundaryFlux proves the all-base physical midpoint law in all four parity/overflow cases and the concrete rec2 ordinary-return necessary condition. Actual exterior agreement below the cut, literal suffix return and actual width growth derive T=192k, the mod99 balance and the weighted central sum divisible by9. No independent carry or charge-return premise; source nB=11/phase-zero alignment. | [Exact registry](../../lean/registry.d/PaperCentreBoundaryFlux.json); [proof map](../digit-carry/conservation/physical-midpoint-flux.md). Random controls are not theorem claims. |
| [Agent3CubicParityNoGo](../../results/digit-carry/covariance/cubic-parity-no-go.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3FiveCellPhaseCovariance](../../results/digit-carry/covariance/five-cell-phase-covariance.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3FourCellBoundaryTransport](../../results/boundaries/centre-flux/four-cell-boundary-transport.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3FourCellPhaseCovariance](../../results/digit-carry/covariance/four-cell-phase-covariance.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3FourStepSource](../../results/boundaries/centre-flux/four-step-source.md) | **Complete mathematical cancellation theorem:** PaperFourStepCentreSource derives the shared actual central digit, exact four-step midpoint sum divisible9, and arbitrary even-start(1010)^k source cancellation with exact+2k length. Explicit central weighted sum and rec2 even length classes follow without a centre-width, cut, exterior or return premise in the universal theorem. | [Exact registry](../../lean/registry.d/PaperFourStepCentreSource.json); separately computed width5 sharpness census excluded. |
| [Agent3FullBooleanLocalParity](../../results/digit-carry/covariance/full-boolean-local-parity.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3OutputLanguage](../../results/automata/output-languages/output-language.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3PairSourceClosure](../../results/boundaries/centre-flux/pair-source-closure.md) | PaperPairSourceClosure completes actual correlated10/20 pair alphabets, exact99/90 source-only relaxation for arbitrary pair sequences, ordinary trace containment, and the actual rec2 returned odd-class weighted defect unequal8mod11 for every width/cut/positive lap count. Exact physical source,48 local balances and two seeds derive the unbounded arithmetic; no relaxed-residue realization claim or supplied charge/clock recurrence. Separate computational controls excluded. | Complete source mathematical scope; see registered endpoints. |
| [Agent3Phase6ShoulderEraser](../../results/periodic/spatial-48-repair/phase6-shoulder-eraser.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3PhaseBetaNoGo](../../results/digit-carry/covariance/phase-beta-no-go.md) | Complete original rec2 actual-carry classification for every M>=2: covariance exists iff M divides99, via PaperPhaseCarryCovariance. Exact finite interface: 392 independent phase/carry coordinates with beta0 normalized; all original reference/signed-single-site tests, literal integer witnesses and divisor sufficiency retained. | PaperPhaseCarryCovariance; see exact source map and registry. |
| [Agent3PhaseRigidity](../../results/automata/exterior-position/phase-rigidity.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3QuadraticParityNoGo](../../results/digit-carry/covariance/quadratic-parity-no-go.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3Rec2PerturbationRadius](../../results/digit-carry/covariance/rec2-perturbation-radius.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3ScalarCarryModuli](../../results/digit-carry/covariance/scalar-carry-moduli.md) | Complete every-modulus classification: PaperScalarCarryModuli. Exact source W2/A2 data, actual unique binary cyclic descending carries, checked integer gcd/Bezout witnesses, universal iff M divides99 and M divides alpha, and unique canonical residue0. Original carry lists are identified internally; no supplied scalar charge relation is used. | None detected by exact-name search. |
| [Agent3SevenCellPhaseCovariance](../../results/digit-carry/covariance/seven-cell-phase-covariance.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3SixCellPhaseCovariance](../../results/digit-carry/covariance/six-cell-phase-covariance.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3SpatialWeightsMod198](../../results/digit-carry/covariance/spatial-weights-mod198.md) | **Complete source theorem:** PaperSpatialWeightsMod198 proves the exact2252-test domain and actual cyclic carry existence/uniqueness, all four full integer certificates and the modulo4 obstruction, actual mod2/mod99 sufficiency and explicit CRT weights. For every M>=2, feasibility of the full768 independent spatial/phase weights normalized modulo M is equivalent to M dividing198. No modulus cap or supplied matrix solution. | [PaperSpatialWeightsMod198](../../lean/registry.d/PaperSpatialWeightsMod198.json) |
| [Agent3ThreeCellBooleanNoGo](../../results/digit-carry/covariance/three-cell-boolean-no-go.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3ThreeCellBoundaryTransport](../../results/boundaries/centre-flux/three-cell-boundary-transport.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent3TimeVaryCarryNoGo](../../results/digit-carry/covariance/time-vary-carry-no-go.md) | Complete original rec2 actual-carry classification for every M>=2: covariance exists iff M divides99, via PaperPhaseCarryCovariance. Exact finite interface: 384 independent temporal carry coordinates with all beta fixed1; all original reference/signed-single-site tests, literal integer witnesses and divisor sufficiency retained. | PaperPhaseCarryCovariance; see exact source map and registry. |
| [Agent3VectorCarryCovariance](../../results/digit-carry/covariance/vector-carry-covariance.md) | Complete original rec2 actual-carry classification for every M>=2: covariance exists iff M divides99, via PaperPhaseCarryCovariance. Exact finite interface: 48 phase-independent carry coordinates with all beta fixed1; all original reference/signed-single-site tests, literal integer witnesses and divisor sufficiency retained. | PaperPhaseCarryCovariance; see exact source map and registry. |
| [Agent4MaskDFSSoundness](../../results/certificates/horizon-search/coefficient-carry-mask-soundness.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5Gamma0FirstDefectGate](../../results/periodic/p12-defects/gamma0-first-defect-gate.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12AllPhaseKernel](../../results/periodic/p12-defects/p12-all-phase-kernel.md) | **Formalized finite subset:** K1Finite registers the actual `K1Kernel.step_value`, selected cell equivalences for all12 phases at lengths146/147 and phases0/4/8 at lengths400/401, and `local_equations_give_table`. **Remaining:** the source's arbitrary-band-length, every-interior-site kernel theorem and realizability of modified words; finite local equations do not supply these universal physical bridges. | [K1Finite](../../lean/registry.d/K1Finite.json); [exact K1 audit](../audit_2026-10-28/FORMALIZATION_K1.md); [recent scope review](recent-statement-audit.md) |
| [Agent5P12BulkCollisionTransfer](../../results/periodic/p12-defects/p12-bulk-collision-transfer.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12CarryExcursionBound](../../results/periodic/p12-defects/p12-carry-excursion-bound.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12ExponentialFiber](../../results/periodic/p12-defects/p12-exponential-fiber.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12InvisibleDefect](../../results/periodic/p12-defects/p12-invisible-defect.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12NonErasingFrontJump](../../results/periodic/p12-defects/p12-non-erasing-front-jump.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12OverflowTransfer](../../results/periodic/p12-defects/p12-overflow-transfer.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12SharpChangedRuns](../../results/periodic/p12-defects/p12-sharp-changed-runs.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12StrictContiguousNoErase](../../results/periodic/p12-defects/p12-strict-contiguous-no-erase.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12ThreeStepExponentialFibre](../../results/periodic/p12-defects/p12-three-step-exponential-fibre.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent5P12TwoStepConnectedCoalescence](../../results/periodic/p12-defects/p12-two-step-connected-coalescence.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent6NineRailCentreRenewal](../../results/bands/neutral-renewal/nine-rail-centre-port-criterion.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent722OverflowTopGrowth](../../results/bands/neutral-exteriors/overflow-top-growth-width-ledger.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Agent9F1AllPeriodRecurrence](../../results/automata/f1-overflow-language/all-period-count-recurrence.md) | **Formalized subset:** F1Semigroup's `F1.recurrence`, `recurrence_n` and `initial_values` prove the accepted-word recurrence for every n>=10 and the stated initial values. **Remaining:** the formal generating-function identity and nonzero Hankel determinant/minimal-order argument; these are not endpoints of F1Recurrence.lean. | [F1Semigroup](../../lean/registry.d/F1Semigroup.json); [recurrence module](../../lean/P196/F1Semigroup/F1Recurrence.lean); [recent scope review](recent-statement-audit.md) |
| [Agent9F1MinimalDFA](../../results/automata/f1-overflow-language/minimal241-state-dfa.md) | **Formalized mathematical subset:** `F1.reachable_relations_434`, `minimal_dfa_241`, `minimal_dfa_241_spec` and `acc104` establish the434-state reachable relation automaton, the minimal241-state language recognizer and its104 accepting states. The source's random evaluations, length0..60 numerical comparisons, published necklace controls and individual partition-refinement census remain separate computations; no whole-source certification is inferred. | [F1Semigroup](../../lean/registry.d/F1Semigroup.json); [minimality module](../../lean/P196/F1Semigroup/F1MinDFA.lean); [distinctness module](../../lean/P196/F1Semigroup/F1Distinct.lean); [recent scope review](recent-statement-audit.md) |
| [Agent9F1Periods3360](../../results/automata/f1-overflow-language/necklace-counts-periods33-to60.md) | **Unmapped all-period count claim:** F1Semigroup supplies the434-state relation automaton, not the source's all-p mod9 binary-carry-word formulas. The p33..60 necklace/weight/primitive CSV totals and independent finite FKM controls remain computational observations with their original bounds. | [F1Semigroup support](../../lean/registry.d/F1Semigroup.json); [recent scope review](recent-statement-audit.md) |
| [Agent9F1PowerClosure](../../results/automata/f1-overflow-language/power-closure.md) | **Formalized subset:** `F1.power_closure` and `F1.nilpotency_histogram` prove repetition closure and the exact rejected-relation histogram. **Remaining:** the separate Burnside/Mobius weighted necklace formulas and the finite p<=60 comparison controls; they are not consequences already registered as source endpoints. | [F1Semigroup](../../lean/registry.d/F1Semigroup.json); [power module](../../lean/P196/F1Semigroup/F1Power.lean); [histogram module](../../lean/P196/F1Semigroup/F1PowerHist.lean); [recent scope review](recent-statement-audit.md) |
| [AgentAC35AllPhaseRootedCut](../../results/boundaries/template-pumping/p12-m9-all-phase-rooted-cut.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN01LockedTwoBandDiagonal](../../results/certificates/counter-pumping/locked-two-band-diagonal.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN02RegularCentreFormat](../../results/automata/regular-centres/regular-centre-format.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN03MorphicBranchBand](../../results/bands/morphic/fibonacci-thue-morse-branching-bulk.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN03MorphicCentreBridge](../../results/automata/substitution-centres/morphic-centre-bridge.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN04FoldedRegularInvariant](../../results/automata/regular-centres/folded-regular-invariant.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN05BalancedGliderStrip](../../results/certificates/travelling-defects/balanced-glider-strip.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN07FoldedRegularSafety](../../results/automata/regular-centres/folded-regular-safety.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN07PhaseDFAControl](../../results/automata/regular-centres/phase-dfa-control.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN07TwoTrackStrictSafety](../../results/automata/regular-centres/two-track-strict-safety.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN08ExactPalindromeGuard](../../results/automata/regular-centres/exact-palindrome-guard.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN08FoldedRegular](../../results/automata/regular-centres/folded-regular.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN10ArbitraryFiniteDecimalShell](../../results/bands/guarded-shells/arbitrary-finite-decimal-shell.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN10SharpGuardSpeed](../../results/bands/guarded-shells/sharp-guard-speed.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN10UniversalPumpLemma](../../results/bands/guarded-shells/universal-pump-lemma.md) / [report](../bands/guarded-shells/universal-pump-lemma.md) | **Formalized subset**: P8UniversalPump proves the exact canonical normalization, actual successor pairword and tile-count-independent successor centre for every bounded finite centre, including nonsymmetric centres, and every positive tile count. This supplies the source's actual one-step insertion bridge. Its reference-return lift requires a positive period T divisible by 8, a complete raw return with nonnegative tile gain and the conservative reserve q0>=T; `t240_return_suffices` is the stated specialization. **Separate proved scope:** P8SharpShield240 now proves the sufficient q11/T240 protection threshold and its exact complete-return equivalence; global minimality of reserve 11 is not claimed. **Remaining:** the distinct sharp q5/T80 threshold and original 288-symbolic/2400-integer control counts are not supplied by these packages; the counts remain computational provenance. No returning centre is supplied. P8SharpShield's separate T160/q8 result remains a different target. | [Exact P8UniversalPump registry](../../lean/registry.d/P8UniversalPump.json); [proof map](../periodic/period-eight/universal-insertion-and-return-criterion.md); [P8SharpShield240 registry](../../lean/registry.d/P8SharpShield240.json) and [scope](../periodic/period-eight/rec0-240-step-sharp-protection.md). |
| [AgentN13ShearedCarryTile88](../../results/periodic/spatial-20-gliders/sheared-carry-tile88.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN14CarrySets](../../results/certificates/carry-interfaces/carry-sets.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN15DyadicFifteenStepNeutralRun](../../results/automata/substitution-centres/dyadic-fifteen-step-neutral-run.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN15DyadicFoldedCarry](../../results/automata/substitution-centres/dyadic-folded-carry.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN15DyadicSevenEdgeLocality](../../results/automata/substitution-centres/dyadic-seven-edge-locality.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN15ThirtySixStateSpacetimeRenorm](../../results/automata/substitution-centres/thirty-six-state-spacetime-renorm.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN15ThirtyTwoStateSpatialRenorm](../../results/automata/substitution-centres/thirty-two-state-spatial-renorm.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN16DecimalDefect22Clock](../../results/periodic/spatial-20-gliders/decimal-defect22-clock.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN17NonstationaryWakePump](../../results/periodic/spatial-20-gliders/nonstationary-wake-pump.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN19AllCounterPumping20k](../../results/periodic/two-band-pumping/all-counter-pumping20k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN19CounterSynchronizedSixCycle](../../results/periodic/two-band-pumping/counter-synchronized-six-cycle.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN19OptimizedDePumping20k](../../results/periodic/two-band-pumping/optimized-de-pumping20k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN19UniversalTwoCounter](../../results/periodic/two-band-pumping/universal-two-counter.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN20AffineSheets](../../results/certificates/affine-words/affine-sheets.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN21P12TransducedPacketTrain](../../results/periodic/p12-packets/p12-transduced-packet-train.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN22Rec2U3WallRepair72](../../results/periodic/spatial-48-repair/rec2-u3-wall-repair72.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN24DecimalCarryClockLatch](../../results/certificates/carry-interfaces/decimal-carry-clock-latch.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN24HybridNeutralLatticeFront](../../results/bands/mixed-band-interfaces/hybrid-neutral-lattice-front.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN26BinaryEmitterGate](../../results/boundaries/inverse-returns/binary-emitter-gate.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN27AntiphaseFrontContract](../../results/boundaries/centre-renewal/antiphase-front-contract.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN28CarryGaugeFunnel](../../results/dynamics/collision-fibres/carry-gauge-funnel.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN28FourStepParticleEraser](../../results/periodic/packet-erasers/four-step-particle-eraser.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN28LongPump20000](../../results/bands/mixed-band-interfaces/three-domain-20000-step-family.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN28MovingJointPump](../../results/certificates/pumping/multiple-carry-loop-slots.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN28SlidingCuts](../../results/certificates/counter-pumping/sliding-cuts.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN29GeometricWords](../../results/certificates/affine-words/geometric-words.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentN30PeriodicBuffer20000](../../results/bands/finite-horizon/period-two-buffer20000.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentQ09CarryPortCentralizer](../../results/digit-carry/symmetry/alphabet-carry-centralizer.md) | Universal carry-column classification, arbitrary-length normalization, physical root-port obstruction, global canonical digit-permutation classification, positive place scaling, both directions of eventual translation, and complement/reversal counterexamples: PaperCarryCentralizer. One-step pair-fibre invariance is already covered by ReverseAddInverse.same_width_step_eq_iff_pair_sums. No regenerative boundary junction is asserted. | None detected by exact-name search. |
| [AgentQ09RootedP8StateDependentRigidity](../../results/obstructions/symmetry/p8-rooted-carry-preserving-rigidity.md) | All bounded centres of every length, actual incoming carries, complete local lift iff and unique coefficient bijections, and published p8 exterior identity obstruction: PaperRootedSymmetry. Factorial cardinality and incidental finite controls are not separately formalized. | None detected by exact-name search. |
| [AgentQ09TStarSymmetry](../../results/obstructions/symmetry/tstar-phase-zero-carry-preserving-rigidity.md) | Full phase-zero all-interior-width rigidity using actual B34 and quotient carries: PaperRootedSymmetry. The twelve-phase candidate-count census remains computed. | None detected by exact-name search. |
| [AgentQ14MorphicIncrementCriterion](../../results/automata/substitution-growth/bounded-morphic-length-increments.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentQ21SlowManifoldChargeGate](../../results/digit-carry/modular-charges/two-counter-slow-cycle-charge-condition.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentR20TwoStripPumping](../../results/certificates/pumping/two-strip-physical-commutation.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentR33P12Mod11ParityCorrection](../../results/digit-carry/modular-charge/p12-m9-mod11-centre-parity-correction.md) | Folded-word parity identity and corrected mod-11 gate: PaperMod11. | None detected by exact-name search. |
| [AgentR34ChargeZeroOddSafety](../../results/bands/absorbing/charge-zero-three-letter-safety.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentS12EvenCentre101Projection](../../results/digit-carry/modular-charge/even-centre-mod101-projection.md) | Complete source projection theorem: PaperPhysical101 proves all-width folded moments, all16 independent root/counter classes, exact junction and even-palindrome residue counts with actual word witnesses, and the necessary actual120-step rooted checksum. The separate historical R18 fixed-seam extension remains outside. | [Exact registry](../../lean/registry.d/PaperPhysical101.json); [proof map](../digit-carry/charges/physical-mod101-projection-and-cocycles.md). |
| [AgentS12EvenCentreCarrySourceDelta](../../results/digit-carry/modular-charge/even-centre-mod101-carry-source-increment.md) | Complete five-copy physical carry-source delta: PaperPhysical101 derives all ports from the actual normalizer, checks all30 motif resets, retains the terminal carry, and supplies ordinary numeric adapters. Every bounded center is covered; no seam existence or sufficient return criterion is claimed. | [Exact registry](../../lean/registry.d/PaperPhysical101.json); [proof map](../digit-carry/charges/physical-mod101-projection-and-cocycles.md). |
| [AgentS37CyclicSeamPumping](../../results/boundaries/cyclic-seams/cyclic-seam-finite-window-pumping.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentS38OddCentreCarrySourceDelta](../../results/digit-carry/modular-charges/odd-centre-mod-101-carry-source-delta.md) | Complete odd-center source delta: PaperPhysical101 covers arbitrary bounded centers and actual motif realizations, including exact center/suffix source contributions, all reset ports and the terminal carry. Physical seam closure remains separate. | [Exact registry](../../lean/registry.d/PaperPhysical101.json); [proof map](../digit-carry/charges/physical-mod101-projection-and-cocycles.md). |
| [AgentS38OddCentreEndpointMoment](../../results/digit-carry/modular-charges/odd-centre-mod-101-endpoint-moment.md) | Complete all-width odd-center moment theorem: PaperPhysical101 derives physical midpoint parity, all16 phase classes, exact120/240-step actual-clock cocycles and checksums, and original rooted-template adapters for any palindromic center. No supplied moment/carry recurrence or center decomposition is assumed. | [Exact registry](../../lean/registry.d/PaperPhysical101.json); [proof map](../digit-carry/charges/physical-mod101-projection-and-cocycles.md). |
| [AgentU01P8M48PortContract](../../results/boundaries/port-contracts/p8-m48-rooted-prefix.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentU16ChargeCocycle](../../results/digit-carry/cocycles/full-pairword-mod999.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentU47CyclotomicCarryCocycle](../../results/digit-carry/cocycles/tstar-cyclotomic-mod31.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentV05X11EndpointCarryCorrection](../../results/certificates/edge-soundness/rotation-sheet-terminal-carry-correction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentV08CentralRunIndexAudit](../../results/bands/shielding/central-run-full-word-index-correction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentV09AlltimePhysicalW30Counterexample](../../results/obstructions/safety/period-five-interior-one-step-palindrome.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW01ThreeBodyScatteringShield](../../results/periodic/spatial-20-gliders/three-body-scattering-shield.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW04ExponentialRectangleFibre](../../results/dynamics/collision-fibres/exponential-rectangle-fibre.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW04IndependentCounterRectangle](../../results/periodic/two-band-pumping/independent-counter-rectangle.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW04PositiveRebound](../../results/periodic/two-band-pumping/positive-rebound.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW04TwelveStepResourceTransfer](../../results/periodic/two-band-pumping/twelve-step-resource-transfer.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW05AllQThreeRenewals](../../results/boundaries/centre-renewal/all-q-three-renewals.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW06AllLengthReset](../../results/dynamics/collision-fibres/all-length-reset.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW06Regular16Automaton](../../results/dynamics/collision-fibres/two-state-regular-carry-erasure-automaton.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW06RegularCarryErase](../../results/dynamics/collision-fibres/regular-carry-erasure-language.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW07ReverseFibre20k](../../results/dynamics/collision-fibres/backward-pairword-decoding-and-exponential-fibres.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW07TensorTwoStep](../../results/dynamics/collision-fibres/p20-spatial-and-central-carry-erasers.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW07TwoStepCentreEraser](../../results/dynamics/collision-fibres/two-step-centre-eraser.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW07UniformBackwardFibres](../../results/dynamics/collision-fibres/uniform-backward-fibres.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW08UniversalTripleRenewalShield](../../results/bands/guarded-shells/universal-triple-renewal-shield.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW09SixtyStepCoreRecharge](../../results/boundaries/centre-renewal/sixty-step-core-recharge.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW09TransientCoreReplenishment](../../results/boundaries/centre-renewal/transient-core-replenishment.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW10UniversalCyclicMoat20k](../../results/periodic/cyclic-carry-crystals/universal-cyclic-moat20k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW11FourCornerPolynomial](../../results/periodic/affine-packets/four-corner-polynomial.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW11PhaseSynchronizer](../../results/periodic/affine-packets/phase-synchronizer.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW11ThreePacketPolynomial](../../results/periodic/affine-packets/three-packet-polynomial.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW12FourDigitPump](../../results/periodic/affine-packets/four-digit-pump.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW12Sharp20kThreshold](../../results/bands/finite-horizon/four-digit-pump-sharp20000-threshold.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW12SixDigit100k](../../results/periodic/affine-packets/six-digit100k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW12SixDigitPumps20k](../../results/bands/finite-horizon/six-digit-pumps20000.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW13ChargeBalancedDipole](../../results/periodic/packet-erasers/charge-balanced-dipole.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW13FourStepPhaseLift](../../results/periodic/packet-erasers/four-step-phase-lift.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW13ThreeStepP8Eraser](../../results/periodic/packet-erasers/three-step-p8-eraser.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW14LocalCarryGauge20k](../../results/periodic/packet-erasers/local-carry-gauge20k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW18GroupedDecimalZipper](../../results/certificates/affine-words/grouped-decimal-zipper.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW19TwoStepPacketErasure](../../results/periodic/packet-erasers/two-step-packet-erasure.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW19UniversalContextErasure](../../results/periodic/packet-erasers/universal-context-erasure.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW22AntiphaseNineHinge20000](../../results/bands/nine-reservoirs/antiphase-nine-hinge20000.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW22ParametricHingePump20000](../../results/bands/nine-reservoirs/parametric-hinge-pump20000.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW23DenseP48Gluing](../../results/periodic/spatial-48-repair/dense-p48-gluing.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW24ComplementDualTwoFront](../../results/bands/complement-fronts/complement-dual-two-front.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW26FiveTermAffine1024](../../results/certificates/affine-words/five-monomial-affine-digit-certificate.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW27Grafted196NineBand](../../results/bands/nine-reservoirs/196-shell-graft-nine-band-family.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW27TwelveEdgeNineRecharge](../../results/boundaries/centre-renewal/twelve-edge-nine-recharge.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW28ModularEraser](../../results/periodic/packet-erasers/modular-eraser.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW29CarryParikh](../../results/automata/carry-spectrum/carry-parikh.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW29HigherGram](../../results/automata/carry-spectrum/higher-gram.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW30MirrorLockedCarrier26710](../../results/periodic/five-site-carriers/mirror-locked-carrier26710.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW30OddFiveCarrier](../../results/periodic/five-site-carriers/odd-five-carrier.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentW30PhysicalTwoSheetReset](../../results/periodic/five-site-carriers/physical-two-sheet-reset.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX02BinaryFunnel](../../results/dynamics/collision-fibres/binary-funnel.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX04ExactZeroCorridorBudget](../../results/bands/zero-corridors/exact-zero-corridor-budget.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX05AffineTwoCorridor](../../results/bands/affine-corridors/affine-two-corridor.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX06ComplementTwist](../../results/bands/mixed-band-interfaces/complement-twist.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX07CollisionRepair](../../results/bands/complement-piston/complement-piston-post-collision-repair.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX07ComplementPistonProof](../../results/bands/complement-piston/complement-nine-conditional-frontier-law.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX07MirrorGaugeFibres](../../results/dynamics/collision-fibres/complement-piston-exponential-preimage-fibres.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX07NinePiston](../../results/bands/complement-piston/repdigit-nine-piston-finite-frontier.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX07RepdigitFrontier](../../results/bands/complement-piston/repdigit-frontier-finite-pumping.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX07RepunitQuotient](../../results/dynamics/repunit-quotients/scalar-repunit-quotient-renewal.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX09AutomaticSpacetime](../../results/certificates/automatic-spacetime/automatic-spacetime.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX10ComplementaryChargeFission20000](../../results/periodic/affine-packets/complementary-charge-fission20000.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX10TransparentOverlapFormat](../../results/certificates/affine-words/transparent-overlap-format.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX11QuadraticRotationSheets](../../results/certificates/affine-words/quadratic-rotation-sheet-format-corrected.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX13QuadrantAffinePumping](../../results/certificates/counter-pumping/quadrant-affine-pumping.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX14GuardedShell](../../results/bands/guarded-shells/guarded-shell.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX15CoupledDefectPacket](../../results/boundaries/centre-renewal/coupled-defect-packet.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX16AutomaticCarryRibbon](../../results/certificates/automatic-spacetime/automatic-carry-ribbon.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX16ForcedCarryReset](../../results/automata/substitution-centres/forced-carry-reset.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX16NineStepAllWidths](../../results/automata/substitution-centres/thue-morse-nine-step-all-width-reset.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX17ChargeSelectedGate](../../results/dynamics/palindrome-shadows/charge-selected-gate.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX17NeutralCarryGate](../../results/dynamics/palindrome-shadows/neutral-carry-gate.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX17PalindromeShadow20000](../../results/dynamics/shadow-orbits/perturbed-palindrome20000.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX20IndependentDualCounter](../../results/periodic/two-band-pumping/independent-dual-counter.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX20UniformDualPump20k](../../results/periodic/two-band-pumping/uniform-dual-pump20k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX21AdaptiveRadiusWindow100k](../../results/certificates/palindrome-distance/adaptive-radius-window100k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX21RadiusConeCertificate](../../results/certificates/palindrome-distance/radius-cone-certificate.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX22TwoStepCoalescence](../../results/dynamics/collision-fibres/two-step-coalescence.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX22UniformMosaic20k](../../results/dynamics/collision-fibres/uniform-mosaic20k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX26AdversarialCentreShields](../../results/bands/guarded-shells/adversarial-centre-shields.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX26OddCentreAllL](../../results/bands/guarded-shells/odd-centre-all-l.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX27ParityBeacon](../../results/dynamics/parity-witnesses/parity-beacon.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX27ParityRegeneration](../../results/dynamics/parity-witnesses/even-base-parity-regeneration.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX27ShortBeacon](../../results/dynamics/parity-witnesses/short-beacon.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX28BinaryGaugeAvalanche20k](../../results/digit-carry/base-change/binary-gauge-avalanche20k.md) | Section 1 all-base digit scaling: exact column coboundary, all-length carry history, final carry, canonical input scaling and ordinary numeric reverse-add bridge: PaperCarryBaseChange. RLE semantics and finite-horizon experiments are outside the bundle; k=1 needs the stated zero-correction caveat. | None detected by exact-name search. |
| [AgentX28QuaternaryGaugeShock20k](../../results/digit-carry/base-change/quaternary-gauge-shock20k.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX29CrossPhaseEraserReservoir](../../results/periodic/packet-erasers/cross-phase-eraser-reservoir.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX30MulticolourDipoleFibre](../../results/dynamics/collision-fibres/multicolour-dipole-fibre.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX30TwoBitCarryFreeFibre](../../results/dynamics/collision-fibres/two-bit-carry-free-fibre.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentX30TwoStepAntiMirrorDipoles](../../results/dynamics/collision-fibres/two-step-anti-mirror-dipoles.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentY01MaximalNineCorridorNoRepair](../../results/obstructions/band-renewal/maximal-eighteen-corridor-erosion.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentY04AppendOnlyP8NoGo](../../results/obstructions/band-renewal/append-only-p8-centre-renewal-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentY09TwoCellOverflowCollapse](../../results/obstructions/band-renewal/two-cell-overflow-bulk-collapse.md) | All-base actual cyclic schoolbook carries, overflow collapse, uniform invariance, and arbitrary-time/cycle consequence: PaperTwoCell. Complete decimal nonuniform temporal-cycle classification also formalizes REPORT204/214; no finite-integer bulk embedding is asserted. | None detected by exact-name search. |
| [AgentY12NeutralNineIrreversibility](../../results/obstructions/band-renewal/neutral-nine-sector-no-return.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentY13FirstExitRepunitRigidity](../../results/dynamics/repunit-quotients/repunit-quotient-three-step-return.md) | **Headline divisor census, minimum and construction covered**: Sections 1–4 unrestricted first/second-sum divisor iff, exact h3/k4/Q555 exception and all five source inputs via `PaperX07SecondDivisors`; Section 5's all-width construction via `PaperX07ShortReturns`; minimality and universal shortest-return endpoint via `PaperX07Rigidity`. The final all-width next-exit recurrence, actual guarded chain and no-three-addition restart are now covered by PaperX07NextExit. | None detected by exact-name search. |
| [AgentY13X07Renewal](../../results/dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md) | **Formalized source statements**: PaperX07Renewal covers Sections 2–3 eleven-addition doubling at every even h>=42 and arbitrary X/Y-word transitions. PaperX07PalindromicSources completes every nonempty palindromic count-list source and every bounded realization of its signed differences. PaperX07Rigidity supplies Sections 4–5 actual-orbit classification and shortest-return minimality. PaperX07NextExit proves the shortest-return next-exit chain; PaperX07Predecessors completes Sections 6–7 predecessor, return-length and both next-exit nonrestart arguments, with their actual guards and registered width bounds retained. PaperX07PalindromicSources extends the history and nonrestart conclusions to the full palindromic-count source family. **Remaining:** other return mechanisms and indefinite composition remain open; the source's finite Python control runs are separate computational evidence. | [Doubling proof map](../dynamics/repunit-quotients/eleven-addition-doubling-formalization.md); [rigidity](../dynamics/repunit-quotients/universal-three-addition-rigidity.md); [next exit](../dynamics/repunit-quotients/next-exit-after-shortest-return.md); [predecessors](../dynamics/repunit-quotients/actual-predecessor-restrictions.md); [full source family](../dynamics/repunit-quotients/palindromic-count-source-construction.md). |
| [AgentY15BeattyWindingCharge](../../results/digit-carry/modular-charges/beatty-sheet-winding-charge.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentY16KinkCrystalCharge](../../results/digit-carry/modular-charges/period-three-kink-crystal-mod-nine-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentY18P12CentreCharge216](../../results/digit-carry/modular-charge/p12-m9-centre-charge216.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [AgentY22PaperfoldingFixedCollarNoGo](../../results/obstructions/morphic-renewal/paperfolding-fixed-collar.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [BandCensusS8ErosionGA](../../results/computations/periodic-bands/length-eight-census-and-erosion.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [BirthTowersT16T55](../../results/computations/closed-histories/birth-towers-period-16-and-55.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Chain1PortCells](../../results/boundaries/periodic-ports/neutral-nine-clock-0001-port-cells.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Clock0001ThreeDividesR](../../results/computations/exterior-census/clock-0001-repeat-divisibility-by-three.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [E1Bauto6Correctness](../../results/computations/position-automata/bauto6-packed-state-correctness.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [E1Skipped127NoGo](../../results/computations/position-automata/skipped-127-bit-necklace-exclusion.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [E2ExtremeUniformIsolation](../../results/obstructions/absorbing-lattices/all-base-extreme-uniform-isolation.md) | All-base unique closed extreme predecessors: PaperExtremeIsolation. PaperExtremeRoots completes the actual physical-root unreachability at every positive spatial depth, all bases, positive temporal periods and overflow streams, including the all-zero stream. The separate decimal cycle census remains outside scope. | `ExtremeUniformIsolation10` |
| [E2P21M3ChargeObstruction](../../results/digit-carry/cut-charge/period-21-spatial-three-mirror-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [E2P21M9ChargeClassification](../../results/digit-carry/cut-charge/period-21-spatial-nine-charge-classification.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [EdgeRelaxW9NoCentre](../../results/obstructions/finite-centres/period-12-spatial-nine-edge-relaxation.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [ExteriorPeriods41to56](../../results/computations/exterior-census/clock-periods-41-through-56.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [ExteriorUniquenessP9P11m](../../results/computations/exterior-census/clock-0001-nine-repeat-and-period-eleven-uniqueness.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [F2P21AllBaseFirstColumn](../../results/nondecimal/position-automata/period-21-all-base-first-column.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [F2P21InfiniteThreeColumnFamily](../../results/nondecimal/position-automata/period-21-infinite-three-column-family.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [F2P21InfiniteTwoColumnFamily](../../results/nondecimal/position-automata/period-21-infinite-two-column-family.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [IchTowersT24T32T40T56](../../results/computations/closed-histories/towers-period-24-32-40-56.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [MovingWallFormatAndWireNoGo](../../results/boundaries/moving-walls/certificate-format-and-wire-impossibility.md) | **Formalized subset:** MovingWall registers moving-wall step/cycle soundness, base9/base13 controls and the genuine-orbit p11/p12 sustained-nine-wire no-go endpoints. **Remaining:** the source's W0 p12/m9 all-velocity exclusion, rec0 stationary-orbit exclusions, Theorem M9 mod9 flux and finite SAT sweeps retain their PAPER PROOF/COMPUTED scopes. Their encoder correspondence and checked UNSAT certificates are separate obligations. | [MovingWall](../../lean/registry.d/MovingWall.json); [recent scope review](recent-statement-audit.md) |
| [N09BackwardSafetyAutomata](../../results/automata/regular-invariants/backward-safety-synthesis.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [N09FoldedRationalInvariant](../../results/automata/regular-invariants/folded-rational-transducer.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [N09P12DualGrowth240Gate](../../results/dynamics/renewal/p12-m9-dual-growth-240-step-gate.md) | Exact ordinary-orbit signed gains, full parameterization, first positive clock 240 and unique gain vector (3,1): PaperLength. Necessary gates, not existence of a physical return. | None detected by exact-name search. |
| [NestedBand](../../results/bands/nested/two-level-nested-centre-format.md) | **Formalized subset:** NestedBand registers general format/cycle soundness, both base9 controls, the stationary/moving envelope lemmas, actual two-cell wire soundness and specified p11/p12 stationary finite-time/all-period no-go endpoints. **Remaining:** the source's broader moving k-level closure inferences, p12m9 birth-tower censuses, inner-band top closures and direct search outcomes need their own exact source-to-endpoint mapping or certification. Related moving-wall theorems do not automatically certify these broader compound claims. | [NestedBand](../../lean/registry.d/NestedBand.json); [wire module](../../lean/P196/NestedBand/WireNoGo.lean); [recent scope review](recent-statement-audit.md) |
| [NeutralBandNoCapAllPeriods](../../results/bands/neutral/periodic-no-cap-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [P11P12PeriodicLeftPartsNoCentre](../../results/obstructions/finite-centres/period-11-12-left-part-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [P8CentreDepthBound](../../results/periodic/period-eight/fixed-centre-depth-bound.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [P8FixedCentreLen12](../../results/periodic/period-eight/fixed-centre-width12-classification.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [P8FixedCentrePeriods160to576](../../results/periodic/period-eight/fixed-centre-periods160-to576.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [P8FixedPeriodCentresAnyDepth](../../results/periodic/period-eight/fixed-period-centres-any-depth.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [P8Rec0_T14_Refund_Ledger](../../results/periodic/period-eight/rec0-14-step-refund-ledger.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [P8Rec1FixedCentreLen16](../../results/periodic/period-eight/rec1-fixed-centre-width16-classification.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [P8SccLatticesNoCentreAllPeriods](../../results/periodic/period-eight/scc-lattices-no-centres-all-periods.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [PremiseBReachEqualsAgent120](../../results/automata/exterior-reachability/accepting-history-exterior-bijection.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q01CertificateClockGrowth](../../results/certificates/return-guards/fixed-centre-return-clock-growth.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q01TStarCarrySymmetry](../../results/boundaries/period12-three-cell/tstar-complement-reflection-carry-symmetry.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q01TStarCentreSymmetryGate](../../results/boundaries/period12-three-cell/tstar-phase-clock-and-centre-splice-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q03FirstContactInterface](../../results/boundaries/first-contact/decimal-first-lower-half-defect-interface.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q03TStarAdjacentCellRepairNoGo](../../results/boundaries/period12-three-cell/tstar-adjacent-cell-repair-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q03TStarU3FirstContact](../../results/boundaries/period12-three-cell/tstar-u3-first-contact-interface-table.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q04BandPortPumping](../../results/boundaries/periodic-ports/two-width-pumping-and-carry-gate.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q05TStarObstructionUnification](../../results/dynamics/renewal/rooted-tstar/centre-parity-overflow-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q31TStarCarryChargeReduction](../../results/boundaries/period12-three-cell/tstar-width-independent-carry-charge-reduction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Q36TStarMod9PhaseCocycle](../../results/dynamics/renewal/rooted-tstar/mod9-phase-cocycle.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [R08MovingSeamShield](../../results/boundaries/moving-walls/rooted-period-12-spatial-nine-seam-shield.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [ReachDiskRounds6to8](../../results/computations/exterior-census/reachdisk-rounds-six-through-eight.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [S20RootedEpochCarry81](../../results/digit-carry/normalization/rooted-120-step-carry-mod81.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [S20RootedEpochCarryMassTower](../../results/digit-carry/normalization/rooted-120-step-carry-mass-tower.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [S40RootedNumericNonpalindromeGuard](../../results/certificates/return-guards/rooted-120-step-numeric-nonpalindrome.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [S42BandParityMod11](../../results/digit-carry/modular-charges/band-parity-mod11.md) | Exact word identities and all-counter iff gate: PaperMod11. | None detected by exact-name search. |
| [S42PhaseProgressionMod11](../../results/digit-carry/modular-charges/reachable-phase-progression-mod11.md) | All-progression iff gate with even/odd increment and zero-charge cases: PaperMod11. | None detected by exact-name search. |
| [T02FullBandPortCriterion](../../results/boundaries/periodic-ports/period-eight-spatial-twenty-full-band-port.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [T02MovingQDecreaseObstruction](../../results/dynamics/renewal/moving-q-decrease-240-step-obstruction.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [T12CentreLen12SeamLen9](../../results/obstructions/finite-centres/120-step-minimum-centre-and-seam-length.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [T12MinimalCarryCone](../../results/digit-carry/normalization/120-step-minimal-carry-cone.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [T12NoTemplateReturn](../../results/obstructions/finite-centres/rooted-120-step-template-no-return.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [T12Rooted120CutPumping](../../results/dynamics/renewal/rooted-120-step-cut-pumping.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [UniformBandLeftEndsT32](../../results/bands/uniform/left-ends-through-period-32.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [X45MovingSeamPhaseLock](../../results/boundaries/moving-walls/phase-shifted-one-cell-insertion.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |
| [Z45GrowingSeamLengthLedger](../../results/boundaries/moving-walls/120-step-growing-seam-length-ledger.md) | Literal-word and ordinary numeric obstruction: a fixed-centre k+5 return cannot add seam letters: PaperLength. | None detected by exact-name search. |
| [Z45RootedCutShiftObstruction](../../results/boundaries/moving-walls/rooted-nine-band-cut-shift-obstruction.md) | All W9 phases at every positive repeat count: the shifted window disagrees at root index 12; exact cut-span accounting: PaperLength. | None detected by exact-name search. |

## Legacy statement-level audit

See [PaperProofLegacyAudit.md](legacy-statement-audit.md) for the 20 written reports listed by `RESULTS.md`, with already-formalized primitives, duplicate claims, and exact remaining obligations. New `Paper213` work supplies selected missing statements in REPORT_213; `PaperTwoCell` and `PaperBulkFixedPoints` cover specified overlapping bulk claims in REPORT_204/214.

## All report source paths at the baseline

This list includes computations, audits and exploratory reports; inclusion does not assert that the file contains a valid paper proof. Reports which live under `calculation/` are linked by their corresponding result notes and remain part of those notes’ unresolved scope.

- [reports/Agent10Base1286NeutralCycle.md](../nondecimal/neutral-cycles/base-1286-neutral-cycle.md)
- [reports/Agent10Base146NeutralCycle.md](../nondecimal/neutral-cycles/base-146-neutral-cycle.md)
- [reports/Agent10Base50NeutralCycle.md](../nondecimal/neutral-cycles/base-50-neutral-cycle.md)
- [reports/Agent10F2G01InfiniteFamily.md](../nondecimal/period-two-exteriors/period-two-overflow-01-infinite-exterior-family.md)
- [reports/Agent10F2G01LinearDecision.md](../nondecimal/period-two-exteriors/period-two-overflow-01-linear-state-decision.md)
- [reports/Agent10F2G01Mod3.md](../nondecimal/period-two-exteriors/period-two-overflow-01-mod-three-obstruction.md)
- [reports/Agent10F2G01OddExponentCounterexample.md](../nondecimal/period-two-exteriors/period-two-power-of-two-family-counterexample.md)
- [reports/Agent10F2OddBaseG01.md](../nondecimal/period-two-exteriors/period-two-overflow-01-odd-base-obstruction.md)
- [reports/Agent10G01SharpWidth.md](../nondecimal/period-two-exteriors/period-two-overflow-01-sharp-width.md)
- [reports/Agent116Base20Certificate.md](../nondecimal/neutral-cycles/base-20-neutral-certificate.md)
- [reports/Agent11E2P48M4Charge.md](../digit-carry/modular-charges/period-48-alternating-overflow-mod-nine-obstruction.md)
- [reports/Agent12AdjacentOnesFamilyNoGo.md](../obstructions/overflow-schedules/repeated-adjacent-overflows-exterior-exclusion.md)
- [reports/Agent12FifthColumnAllK.md](../obstructions/overflow-schedules/repeated-11000-fifth-column-obstruction.md)
- [reports/Agent12FourthColumnAllK.md](../obstructions/overflow-schedules/repeated-11000-fourth-column-transfer.md)
- [reports/Agent12SixthColumnNoGoAllK.md](../obstructions/overflow-schedules/repeated-11000-sixth-column-obstruction.md)
- [reports/Agent12ThreeColumnAllK.md](../obstructions/overflow-schedules/repeated-11000-three-column-rigidity.md)
- [reports/Agent12TripleOnesRoot.md](../obstructions/overflow-schedules/repeated-triple-overflow-root-obstruction.md)
- [reports/Agent13TernaryNeutralClosure.md](../automata/ternary-centres/ternary-automatic-centre-neutral-case.md)
- [reports/Agent13TernaryOverflowObstruction.md](../automata/ternary-centres/ternary-automatic-centre-overflow-obstruction.md)
- [reports/Agent13TernaryP8PhaseReturn.md](../automata/ternary-centres/ternary-automatic-centre-eight-step-return-obstruction.md)
- [reports/Agent13TernaryP8Rotation.md](../automata/ternary-centres/ternary-automatic-centre-complementary-rotation-obstruction.md)
- [reports/Agent14CarryHammingRadius3.md](../periodic/carry-rigidity/p8-m20-radius-three-carry-isolation.md)
- [reports/Agent14ChargeSaturation.md](../boundaries/complement-compatibility/complemented-centre-modular-feasibility.md)
- [reports/Agent14ComplementTwist.md](../boundaries/complement-compatibility/parity-preserving-complement-return-obstruction.md)
- [reports/Agent14HammingFourCarryRigidity.md](../periodic/carry-rigidity/p8-m20-four-flip-carry-rigidity.md)
- [reports/Agent14OneCarryFlipRigidity.md](../periodic/carry-rigidity/p8-m20-one-flip-carry-rigidity.md)
- [reports/Agent14P8FixedCarryRigidity.md](../periodic/carry-rigidity/p8-fixed-carry-base-rigidity.md)
- [reports/Agent14ParityFlip.md](../boundaries/complement-compatibility/parity-changing-centre-complement-classification.md)
- [reports/Agent16DiagonalInteriorDead.md](../obstructions/overflow-schedules/power-of-two-diagonal-cut-no-edge-family.md)
- [reports/Agent16F2Base4RootClassification.md](../nondecimal/rooted-exterior-schedules/overflow-101100-root-classification.md)
- [reports/Agent16F2ExactIntervalPreimage.md](../automata/exterior-position/integer-interval-backward-feasibility.md)
- [reports/Agent16F2FixedBase4AllBase.md](../nondecimal/rooted-exterior-schedules/overflow-101100-reachable-scc-classification.md)
- [reports/Agent16F2ParametricRootFamily.md](../nondecimal/rooted-exterior-schedules/power-of-two-overflow-root-family.md)
- [reports/Agent16F2Repeated101100.md](../nondecimal/rooted-exterior-schedules/repeated-overflow-101100-root-histories.md)
- [reports/Agent16F2RepeatedSecondNoGo.md](../nondecimal/rooted-exterior-schedules/repeated-overflow-101100-spatial-cycle-classification.md)
- [reports/Agent16F2TwoColumnFamily.md](../nondecimal/rooted-exterior-schedules/power-of-two-overflow-two-column-paths.md)
- [reports/Agent16F2ZeroPartnerReset.md](../automata/exterior-position/zero-partner-reset-and-no-carry-barrier.md)
- [reports/Agent19FiniteCorePumping.md](../certificates/finite-core/finite-core-mirrored-lattice-pumping.md)
- [reports/Agent19SharpCycleBudget.md](../certificates/finite-core/finite-core-cycle-sharp-starting-gap.md)
- [reports/Agent1P8Ref80Lift.md](../certificates/finite-core/p8-reference-width-conditional-all-time-lift.md)
- [reports/Agent3BulkLinearCharges.md](../digit-carry/covariance/bulk-linear-charges.md)
- [reports/Agent3CentreBoundaryFlux.md](../boundaries/centre-flux/centre-boundary-flux.md)
- [reports/Agent3CubicParityNoGo.md](../digit-carry/covariance/cubic-parity-no-go.md)
- [reports/Agent3FiveCellPhaseCovariance.md](../digit-carry/covariance/five-cell-phase-covariance.md)
- [reports/Agent3FourCellBoundaryTransport.md](../boundaries/centre-flux/four-cell-boundary-transport.md)
- [reports/Agent3FourCellPhaseCovariance.md](../digit-carry/covariance/four-cell-phase-covariance.md)
- [reports/Agent3FourStepSource.md](../boundaries/centre-flux/four-step-source.md)
- [reports/Agent3FullBooleanLocalParity.md](../digit-carry/covariance/full-boolean-local-parity.md)
- [reports/Agent3OutputLanguage.md](../automata/output-languages/output-language.md)
- [reports/Agent3PairSourceClosure.md](../boundaries/centre-flux/pair-source-closure.md)
- [reports/Agent3Phase6ShoulderEraser.md](../periodic/spatial-48-repair/phase6-shoulder-eraser.md)
- [reports/Agent3PhaseBetaNoGo.md](../digit-carry/covariance/phase-beta-no-go.md)
- [reports/Agent3PhaseRigidity.md](../automata/exterior-position/phase-rigidity.md)
- [reports/Agent3QuadraticParityNoGo.md](../digit-carry/covariance/quadratic-parity-no-go.md)
- [reports/Agent3Rec2PerturbationRadius.md](../digit-carry/covariance/rec2-perturbation-radius.md)
- [reports/Agent3ScalarCarryModuli.md](../digit-carry/covariance/scalar-carry-moduli.md)
- [reports/Agent3SevenCellPhaseCovariance.md](../digit-carry/covariance/seven-cell-phase-covariance.md)
- [reports/Agent3SevenCellSourceCycles.md](../digit-carry/covariance/seven-cell-source-cycles.md)
- [reports/Agent3SixCellPhaseCovariance.md](../digit-carry/covariance/six-cell-phase-covariance.md)
- [reports/Agent3SpatialWeightsMod198.md](../digit-carry/covariance/spatial-weights-mod198.md)
- [reports/Agent3ThreeCellBooleanNoGo.md](../digit-carry/covariance/three-cell-boolean-no-go.md)
- [reports/Agent3ThreeCellBoundaryTransport.md](../boundaries/centre-flux/three-cell-boundary-transport.md)
- [reports/Agent3TimeVaryCarryNoGo.md](../digit-carry/covariance/time-vary-carry-no-go.md)
- [reports/Agent3VectorCarryCovariance.md](../digit-carry/covariance/vector-carry-covariance.md)
- [reports/Agent5Gamma0FirstDefectGate.md](../periodic/p12-defects/gamma0-first-defect-gate.md)
- [reports/Agent5P12AllPhaseKernel.md](../periodic/p12-defects/p12-all-phase-kernel.md)
- [reports/Agent5P12BulkCollisionTransfer.md](../periodic/p12-defects/p12-bulk-collision-transfer.md)
- [reports/Agent5P12CarryExcursionBound.md](../periodic/p12-defects/p12-carry-excursion-bound.md)
- [reports/Agent5P12ExponentialFiber.md](../periodic/p12-defects/p12-exponential-fiber.md)
- [reports/Agent5P12InvisibleDefect.md](../periodic/p12-defects/p12-invisible-defect.md)
- [reports/Agent5P12NonErasingFrontJump.md](../periodic/p12-defects/p12-non-erasing-front-jump.md)
- [reports/Agent5P12OverflowTransfer.md](../periodic/p12-defects/p12-overflow-transfer.md)
- [reports/Agent5P12SharpChangedRuns.md](../periodic/p12-defects/p12-sharp-changed-runs.md)
- [reports/Agent5P12StrictContiguousNoErase.md](../periodic/p12-defects/p12-strict-contiguous-no-erase.md)
- [reports/Agent5P12ThreeStepExponentialFibre.md](../periodic/p12-defects/p12-three-step-exponential-fibre.md)
- [reports/Agent5P12TwoStepConnectedCoalescence.md](../periodic/p12-defects/p12-two-step-connected-coalescence.md)
- [reports/Agent712P29M7Superperiod.md](../periodic/bulk-classification/p29-m7-reflected-bulk-classification.md)
- [reports/Agent732P22BHistoryUniqueness.md](../automata/exterior-position/period-22-neutral-exterior-history-uniqueness.md)
- [reports/AgentN01LockedTwoBandDiagonal.md](../certificates/counter-pumping/locked-two-band-diagonal.md)
- [reports/AgentN01TwoBand128StepChain.md](../periodic/two-band-pumping/two-band128-step-chain.md)
- [reports/AgentN01TwoBand20000Replay.md](../periodic/two-band-pumping/two-band20000-replay.md)
- [reports/AgentN01TwoBand480Uniform.md](../periodic/two-band-pumping/two-band480-uniform.md)
- [reports/AgentN02DecimalGlider20000.md](../periodic/spatial-20-gliders/decimal-glider20000.md)
- [reports/AgentN02DecimalReflectingGlider.md](../periodic/spatial-20-gliders/decimal-reflecting-glider.md)
- [reports/AgentN02RegularCentreFormat.md](../automata/regular-centres/regular-centre-format.md)
- [reports/AgentN02RegularPreimageRefinement.md](../automata/regular-centres/regular-preimage-refinement.md)
- [reports/AgentN03MorphicCentreBridge.md](../automata/substitution-centres/morphic-centre-bridge.md)
- [reports/AgentN04FoldedRegularInvariant.md](../automata/regular-centres/folded-regular-invariant.md)
- [reports/AgentN05BalancedGliderStrip.md](../certificates/travelling-defects/balanced-glider-strip.md)
- [reports/AgentN05DecimalMovingPacket.md](../periodic/p12-packets/decimal-moving-packet.md)
- [reports/AgentN05SAT8StepGlider.md](../periodic/p12-packets/sat8-step-glider.md)
- [reports/AgentN05SAT9StepRebound.md](../periodic/p12-packets/sat9-step-rebound.md)
- [reports/AgentN05SATMovingFront.md](../periodic/p12-packets/sat-moving-front.md)
- [reports/AgentN07FoldedRegularSafety.md](../automata/regular-centres/folded-regular-safety.md)
- [reports/AgentN07PhaseDFAControl.md](../automata/regular-centres/phase-dfa-control.md)
- [reports/AgentN07TwoTrackStrictSafety.md](../automata/regular-centres/two-track-strict-safety.md)
- [reports/AgentN08ExactPalindromeGuard.md](../automata/regular-centres/exact-palindrome-guard.md)
- [reports/AgentN08FoldedRegular.md](../automata/regular-centres/folded-regular.md)
- [reports/AgentN10ArbitraryFiniteDecimalShell.md](../bands/guarded-shells/arbitrary-finite-decimal-shell.md)
- [reports/AgentN10Decimal88StepFrontGlider.md](../periodic/spatial-20-gliders/decimal88-step-front-glider.md)
- [reports/AgentN10DecimalPumpCommutation20000.md](../bands/guarded-shells/decimal-pump-commutation20000.md)
- [reports/AgentN10DecimalQuotientShield20000.md](../bands/guarded-shells/decimal-quotient-shield20000.md)
- [reports/AgentN10SharpGuardSpeed.md](../bands/guarded-shells/sharp-guard-speed.md)
- [reports/AgentN10UniversalPumpLemma.md](../bands/guarded-shells/universal-pump-lemma.md)
- [reports/AgentN11BallisticZeroWall.md](../bands/zero-corridors/ballistic-zero-wall.md)
- [reports/AgentN11CarryShadowFamily.md](../bands/zero-corridors/carry-shadow-family.md)
- [reports/AgentN11GuardedShadowFront.md](../bands/guarded-shells/guarded-shadow-front.md)
- [reports/AgentN12CollisionBirthKernel256.md](../bands/zero-corridors/collision-birth-kernel256.md)
- [reports/AgentN12MasterOrbitCollisionSweep.md](../bands/zero-corridors/master-orbit-collision-sweep.md)
- [reports/AgentN12PostcollisionDefectWave.md](../bands/zero-corridors/postcollision-defect-wave.md)
- [reports/AgentN12SeedCorridorCollision60k.md](../bands/zero-corridors/seed-corridor-collision60k.md)
- [reports/AgentN12SeedZeroCorridor20k.md](../bands/zero-corridors/seed-zero-corridor20k.md)
- [reports/AgentN13BipolarPulseCollision.md](../periodic/spatial-20-gliders/bipolar-pulse-collision.md)
- [reports/AgentN13DecimalShearedFront22.md](../periodic/spatial-20-gliders/decimal-sheared-front22.md)
- [reports/AgentN13ShearedCarryTile88.md](../periodic/spatial-20-gliders/sheared-carry-tile88.md)
- [reports/AgentN13ShearedDigitGlider88.md](../periodic/spatial-20-gliders/sheared-digit-glider88.md)
- [reports/AgentN13TwoPulseScattering.md](../periodic/spatial-20-gliders/two-pulse-scattering.md)
- [reports/AgentN14CarrySets.md](../certificates/carry-interfaces/carry-sets.md)
- [reports/AgentN14ClockLift.md](../certificates/carry-interfaces/clock-lift.md)
- [reports/AgentN15DyadicCoreShielding.md](../automata/substitution-centres/dyadic-core-shielding.md)
- [reports/AgentN15DyadicFifteenStepNeutralRun.md](../automata/substitution-centres/dyadic-fifteen-step-neutral-run.md)
- [reports/AgentN15DyadicFoldedCarry.md](../automata/substitution-centres/dyadic-folded-carry.md)
- [reports/AgentN15DyadicSevenEdgeLocality.md](../automata/substitution-centres/dyadic-seven-edge-locality.md)
- [reports/AgentN15FrontScalingProfile.md](../automata/substitution-centres/front-scaling-profile.md)
- [reports/AgentN15ThirtySixStateSpacetimeRenorm.md](../automata/substitution-centres/thirty-six-state-spacetime-renorm.md)
- [reports/AgentN15ThirtyTwoStateSpatialRenorm.md](../automata/substitution-centres/thirty-two-state-spatial-renorm.md)
- [reports/AgentN16DecimalDefect22Clock.md](../periodic/spatial-20-gliders/decimal-defect22-clock.md)
- [reports/AgentN16DecimalProtectedExterior20k.md](../bands/guarded-shells/decimal-protected-exterior20k.md)
- [reports/AgentN16DecimalRegenerationPulse.md](../boundaries/centre-renewal/decimal-regeneration-pulse.md)
- [reports/AgentN17DecimalWake44.md](../periodic/spatial-20-gliders/decimal-wake44.md)
- [reports/AgentN17NonstationaryWakePump.md](../periodic/spatial-20-gliders/nonstationary-wake-pump.md)
- [reports/AgentN17WakeAttractor361.md](../periodic/spatial-20-gliders/wake-attractor361.md)
- [reports/AgentN19AllCounterPumping20k.md](../periodic/two-band-pumping/all-counter-pumping20k.md)
- [reports/AgentN19CounterSynchronizedSixCycle.md](../periodic/two-band-pumping/counter-synchronized-six-cycle.md)
- [reports/AgentN19GrowingJunction20k.md](../periodic/two-band-pumping/growing-junction20k.md)
- [reports/AgentN19OptimizedDePumping20k.md](../periodic/two-band-pumping/optimized-de-pumping20k.md)
- [reports/AgentN19UniversalTwoCounter.md](../periodic/two-band-pumping/universal-two-counter.md)
- [reports/AgentN20AffineSheets.md](../certificates/affine-words/affine-sheets.md)
- [reports/AgentN21Decimal20kMixedPhaseTrain.md](../periodic/p12-packets/decimal20k-mixed-phase-train.md)
- [reports/AgentN21MixedPhaseCarryCollision.md](../periodic/p12-packets/mixed-phase-carry-collision.md)
- [reports/AgentN21OrderedPacketScattering.md](../periodic/p12-packets/ordered-packet-scattering.md)
- [reports/AgentN21P12TransducedPacketTrain.md](../periodic/p12-packets/p12-transduced-packet-train.md)
- [reports/AgentN22Rec2MovingCentre20000.md](../periodic/spatial-48-repair/rec2-moving-centre20000.md)
- [reports/AgentN22Rec2OutwardDrift128.md](../periodic/spatial-48-repair/rec2-outward-drift128.md)
- [reports/AgentN22Rec2U3WallRepair72.md](../periodic/spatial-48-repair/rec2-u3-wall-repair72.md)
- [reports/AgentN23Decimal100kUniformBand.md](../bands/nine-reservoirs/decimal-100000-step-uniform-nine-band.md)
- [reports/AgentN23Decimal20kProtectedBands.md](../bands/nine-reservoirs/decimal-20000-step-protected-nine-bands.md)
- [reports/AgentN23DecimalPartialRadixCorridor.md](../periodic/affine-packets/decimal-partial-radix-corridor.md)
- [reports/AgentN23ParametricDecimal20kBand.md](../bands/nine-reservoirs/decimal-20000-step-nine-band-transducer.md)
- [reports/AgentN23SparsePolynomialDigitBands.md](../certificates/affine-words/sparse-polynomial-digit-bands.md)
- [reports/AgentN24DecimalCarryClockLatch.md](../certificates/carry-interfaces/decimal-carry-clock-latch.md)
- [reports/AgentN24HybridNeutralLatticeFront.md](../bands/mixed-band-interfaces/hybrid-neutral-lattice-front.md)
- [reports/AgentN24P8HybridShortSeed.md](../bands/mixed-band-interfaces/p8-hybrid-short-seed.md)
- [reports/AgentN25CarryFreeSplicing.md](../bands/zero-corridors/carry-free-splicing.md)
- [reports/AgentN25FirewallRecharge.md](../bands/zero-corridors/firewall-recharge.md)
- [reports/AgentN26BinaryEmitterGate.md](../boundaries/inverse-returns/binary-emitter-gate.md)
- [reports/AgentN26CentralSeamRepair.md](../boundaries/centre-renewal/central-seam-repair.md)
- [reports/AgentN26DecimalP8Shield.md](../bands/guarded-shells/decimal-p8-shield.md)
- [reports/AgentN26TwoSectorFront.md](../periodic/spatial-20-gliders/two-sector-front.md)
- [reports/AgentN27AntiphaseFrontContract.md](../boundaries/centre-renewal/antiphase-front-contract.md)
- [reports/AgentN27CentralOverflowFront.md](../boundaries/centre-renewal/central-overflow-front.md)
- [reports/AgentN27DecimalNestedRepairTransient.md](../boundaries/centre-renewal/decimal-nested-repair-transient.md)
- [reports/AgentN28CarryGaugeFunnel.md](../dynamics/collision-fibres/carry-gauge-funnel.md)
- [reports/AgentN28FourStepParticleEraser.md](../periodic/packet-erasers/four-step-particle-eraser.md)
- [reports/AgentN28LongPump20000.md](../bands/mixed-band-interfaces/three-domain-20000-step-family.md)
- [reports/AgentN28PairedInsertion.md](../certificates/counter-pumping/paired-insertion.md)
- [reports/AgentN28SlidingCuts.md](../certificates/counter-pumping/sliding-cuts.md)
- [reports/AgentN29AffinePackets.md](../bands/zero-corridors/affine-packets.md)
- [reports/AgentN29GeometricMiner.md](../bands/nine-reservoirs/geometric-miner.md)
- [reports/AgentN29GeometricWords.md](../certificates/affine-words/geometric-words.md)
- [reports/AgentN30AdversarialCentreCone.md](../bands/guarded-shells/adversarial-centre-cone.md)
- [reports/AgentN30PeriodicBuffer.md](../bands/guarded-shells/periodic-buffer.md)
- [reports/AgentN30TaintEnvelope.md](../bands/guarded-shells/taint-envelope.md)
- [reports/AgentQ21SlowManifoldChargeGate.md](../digit-carry/modular-charges/two-counter-slow-cycle-charge-condition.md)
- [reports/AgentS37CyclicSeamPumping.md](../boundaries/cyclic-seams/cyclic-seam-finite-window-pumping.md)
- [reports/AgentS38OddCentreCarrySourceDelta.md](../digit-carry/modular-charges/odd-centre-mod-101-carry-source-delta.md)
- [reports/AgentS38OddCentreEndpointMoment.md](../digit-carry/modular-charges/odd-centre-mod-101-endpoint-moment.md)
- [reports/AgentW01CollisionProtectedGlider20000.md](../periodic/spatial-20-gliders/collision-protected-glider20000.md)
- [reports/AgentW01NonlinearDaughterGlider20000.md](../periodic/spatial-20-gliders/nonlinear-daughter-glider20000.md)
- [reports/AgentW01ParameterizedThreeBodyEmissionPort.md](../periodic/spatial-20-gliders/parameterized-three-body-emission-port.md)
- [reports/AgentW01ScatteringPhaseCovariance.md](../periodic/spatial-20-gliders/scattering-phase-covariance.md)
- [reports/AgentW01ThreeBodyScatteringShield.md](../periodic/spatial-20-gliders/three-body-scattering-shield.md)
- [reports/AgentW02P12BallisticFront.md](../periodic/p12-packets/p12-ballistic-front.md)
- [reports/AgentW02P12NestedPulseClock40k.md](../periodic/p12-packets/p12-nested-pulse-clock40k.md)
- [reports/AgentW02P12PulseTrain20k.md](../periodic/p12-packets/p12-pulse-train20k.md)
- [reports/AgentW03CapSteeredTenStepRepair.md](../bands/nine-reservoirs/cap-steered-ten-step-repair.md)
- [reports/AgentW03Regenerative99Defect.md](../bands/nine-reservoirs/regenerative99-defect.md)
- [reports/AgentW04ExponentialRectangleFibre.md](../dynamics/collision-fibres/exponential-rectangle-fibre.md)
- [reports/AgentW04IndependentCounterRectangle.md](../periodic/two-band-pumping/independent-counter-rectangle.md)
- [reports/AgentW04PositiveRebound.md](../periodic/two-band-pumping/positive-rebound.md)
- [reports/AgentW04TwelveStepResourceTransfer.md](../periodic/two-band-pumping/twelve-step-resource-transfer.md)
- [reports/AgentW05AllQThreeRenewals.md](../boundaries/centre-renewal/all-q-three-renewals.md)
- [reports/AgentW06AllLengthReset.md](../dynamics/collision-fibres/all-length-reset.md)
- [reports/AgentW06HybridHalfGliderReset.md](../periodic/spatial-20-gliders/hybrid-half-glider-reset.md)
- [reports/AgentW06Regular16Automaton.md](../dynamics/collision-fibres/two-state-regular-carry-erasure-automaton.md)
- [reports/AgentW06RegularCarryErase.md](../dynamics/collision-fibres/regular-carry-erasure-language.md)
- [reports/AgentW07ReverseFibre20k.md](../dynamics/collision-fibres/backward-pairword-decoding-and-exponential-fibres.md)
- [reports/AgentW07TensorTwoStep.md](../dynamics/collision-fibres/p20-spatial-and-central-carry-erasers.md)
- [reports/AgentW07TwoStepCentreEraser.md](../dynamics/collision-fibres/two-step-centre-eraser.md)
- [reports/AgentW07UniformBackwardFibres.md](../dynamics/collision-fibres/uniform-backward-fibres.md)
- [reports/AgentW08UniversalTripleRenewalShield.md](../bands/guarded-shells/universal-triple-renewal-shield.md)
- [reports/AgentW09SixtyStepCoreRecharge.md](../boundaries/centre-renewal/sixty-step-core-recharge.md)
- [reports/AgentW09TransientCoreReplenishment.md](../boundaries/centre-renewal/transient-core-replenishment.md)
- [reports/AgentW10CyclicCarryMoat20k.md](../periodic/cyclic-carry-crystals/cyclic-carry-moat20k.md)
- [reports/AgentW10UniversalCyclicMoat20k.md](../periodic/cyclic-carry-crystals/universal-cyclic-moat20k.md)
- [reports/AgentW11FourCornerPolynomial.md](../periodic/affine-packets/four-corner-polynomial.md)
- [reports/AgentW11PhaseSynchronizer.md](../periodic/affine-packets/phase-synchronizer.md)
- [reports/AgentW11ThreePacketPolynomial.md](../periodic/affine-packets/three-packet-polynomial.md)
- [reports/AgentW12FourDigitPump.md](../periodic/affine-packets/four-digit-pump.md)
- [reports/AgentW12SixDigit100k.md](../periodic/affine-packets/six-digit100k.md)
- [reports/AgentW13ChargeBalancedDipole.md](../periodic/packet-erasers/charge-balanced-dipole.md)
- [reports/AgentW13FourStepPhaseLift.md](../periodic/packet-erasers/four-step-phase-lift.md)
- [reports/AgentW13ThreeStepP8Eraser.md](../periodic/packet-erasers/three-step-p8-eraser.md)
- [reports/AgentW14LocalCarryGauge20k.md](../periodic/packet-erasers/local-carry-gauge20k.md)
- [reports/AgentW16AsymmetricIndependentPump20k.md](../periodic/two-band-pumping/asymmetric-independent-pump20k.md)
- [reports/AgentW16DeeperCut33456.md](../periodic/two-band-pumping/deeper-cut33456.md)
- [reports/AgentW16PhaseTwisted272Macro.md](../periodic/two-band-pumping/phase-twisted272-macro.md)
- [reports/AgentW18Decimal1089Shield.md](../bands/nine-reservoirs/decimal1089-shield.md)
- [reports/AgentW18Decimal1089Shield100k.md](../bands/nine-reservoirs/decimal1089-shield100k.md)
- [reports/AgentW18GroupedDecimalZipper.md](../certificates/affine-words/grouped-decimal-zipper.md)
- [reports/AgentW18PostcollisionPacketWave.md](../bands/nine-reservoirs/postcollision-packet-wave.md)
- [reports/AgentW19TwoStepPacketErasure.md](../periodic/packet-erasers/two-step-packet-erasure.md)
- [reports/AgentW19UniversalContextErasure.md](../periodic/packet-erasers/universal-context-erasure.md)
- [reports/AgentW20ProgrammableDelayClock.md](../boundaries/centre-renewal/programmable-delay-clock.md)
- [reports/AgentW20ProgrammableRenewalGate.md](../boundaries/centre-renewal/programmable-renewal-gate.md)
- [reports/AgentW21DecimalCarryPatch460.md](../boundaries/centre-renewal/decimal-carry-patch460.md)
- [reports/AgentW22AntiphaseNineHinge20000.md](../bands/nine-reservoirs/antiphase-nine-hinge20000.md)
- [reports/AgentW22ParametricHingePump20000.md](../bands/nine-reservoirs/parametric-hinge-pump20000.md)
- [reports/AgentW23ClockedP48RepairAlphabet.md](../periodic/spatial-48-repair/clocked-p48-repair-alphabet.md)
- [reports/AgentW23DenseP48Gluing.md](../periodic/spatial-48-repair/dense-p48-gluing.md)
- [reports/AgentW23P48ThreeStepErasers.md](../periodic/spatial-48-repair/p48-three-step-erasers.md)
- [reports/AgentW24AperiodicSlidingPump20000.md](../bands/complement-fronts/aperiodic-sliding-pump20000.md)
- [reports/AgentW24ComplementDualTwoFront.md](../bands/complement-fronts/complement-dual-two-front.md)
- [reports/AgentW25BandFirstMixed4.md](../bands/mixed-band-interfaces/band-first-mixed4.md)
- [reports/AgentW25HeteroclinicP20P4.md](../bands/mixed-band-interfaces/heteroclinic-p20-p4.md)
- [reports/AgentW26BoundaryEightCocycle.md](../periodic/affine-packets/five-term-affine-boundary-cocycle.md)
- [reports/AgentW26FiveTermAffine1024.md](../certificates/affine-words/five-monomial-affine-digit-certificate.md)
- [reports/AgentW27BoundedOddWitness.md](../orbit196/parity-witnesses/million-step-196-parity-witness-localization.md)
- [reports/AgentW27Grafted196NineBand.md](../bands/nine-reservoirs/196-shell-graft-nine-band-family.md)
- [reports/AgentW27TwelveEdgeNineRecharge.md](../boundaries/centre-renewal/twelve-edge-nine-recharge.md)
- [reports/AgentW28ModularEraser.md](../periodic/packet-erasers/modular-eraser.md)
- [reports/AgentW29CarryParikh.md](../automata/carry-spectrum/carry-parikh.md)
- [reports/AgentW29HigherGram.md](../automata/carry-spectrum/higher-gram.md)
- [reports/AgentW30AdaptiveCarryFibre50473.md](../periodic/five-site-carriers/adaptive-carry-fibre50473.md)
- [reports/AgentW30MirrorLockedCarrier26710.md](../periodic/five-site-carriers/mirror-locked-carrier26710.md)
- [reports/AgentW30OddFiveCarrier.md](../periodic/five-site-carriers/odd-five-carrier.md)
- [reports/AgentW30PhysicalTwoSheetReset.md](../periodic/five-site-carriers/physical-two-sheet-reset.md)
- [reports/AgentX01OverflowLockedNineBand.md](../bands/nine-reservoirs/overflow-locked-nine-band.md)
- [reports/AgentX01SixStepZeroBudgetTwoBand.md](../bands/two-bank-relays/six-step-zero-budget-two-band.md)
- [reports/AgentX01TwoBankNearNeutralRelay.md](../bands/two-bank-relays/two-bank-near-neutral-relay.md)
- [reports/AgentX02BinaryFunnel.md](../dynamics/collision-fibres/binary-funnel.md)
- [reports/AgentX03DelayedCentreRepair.md](../boundaries/centre-renewal/delayed-centre-repair.md)
- [reports/AgentX04CommutingCorridorLattice.md](../bands/zero-corridors/commuting-corridor-lattice.md)
- [reports/AgentX04ExactZeroCorridorBudget.md](../bands/zero-corridors/exact-zero-corridor-budget.md)
- [reports/AgentX05AffineTwoCorridor.md](../bands/affine-corridors/affine-two-corridor.md)
- [reports/AgentX05AffineTwoCorridor20k.md](../bands/affine-corridors/affine-two-corridor20k.md)
- [reports/AgentX06ComplementTwist.md](../bands/mixed-band-interfaces/complement-twist.md)
- [reports/AgentX07CollisionRepair.md](../bands/complement-piston/complement-piston-post-collision-repair.md)
- [reports/AgentX07ComplementPistonProof.md](../bands/complement-piston/complement-nine-conditional-frontier-law.md)
- [reports/AgentX07MirrorGaugeFibres.md](../dynamics/collision-fibres/complement-piston-exponential-preimage-fibres.md)
- [reports/AgentX07NinePiston.md](../bands/complement-piston/repdigit-nine-piston-finite-frontier.md)
- [reports/AgentX07RepdigitFrontier.md](../bands/complement-piston/repdigit-frontier-finite-pumping.md)
- [reports/AgentX07RepunitQuotient.md](../dynamics/repunit-quotients/scalar-repunit-quotient-renewal.md)
- [reports/AgentX08ShortSeedParityFamilies.md](../dynamics/parity-witnesses/short-seed-parity-families.md)
- [reports/AgentX09AutomaticSpacetime.md](../certificates/automatic-spacetime/automatic-spacetime.md)
- [reports/AgentX10ComplementaryChargeFission20000.md](../periodic/affine-packets/complementary-charge-fission20000.md)
- [reports/AgentX10FourSheetMultiGap20000.md](../periodic/affine-packets/four-sheet-multi-gap20000.md)
- [reports/AgentX10FusedCentreCarry20000.md](../periodic/affine-packets/fused-centre-carry20000.md)
- [reports/AgentX10HierarchicalFusionClock20000.md](../periodic/affine-packets/hierarchical-fusion-clock20000.md)
- [reports/AgentX10ThreeLevelFusionClock20000.md](../periodic/affine-packets/three-level-fusion-clock20000.md)
- [reports/AgentX10TransparentOverlapFormat.md](../certificates/affine-words/transparent-overlap-format.md)
- [reports/AgentX11QuadraticRotationSheets.md](../certificates/affine-words/quadratic-rotation-sheet-format-corrected.md)
- [reports/AgentX12DualClockEnvelope.md](../boundaries/centre-renewal/dual-clock-envelope.md)
- [reports/AgentX12TwoClock20000.md](../boundaries/centre-renewal/two-clock20000.md)
- [reports/AgentX12TwoClockCentrePulse.md](../boundaries/centre-renewal/two-clock-centre-pulse.md)
- [reports/AgentX13QuadrantAffinePumping.md](../certificates/counter-pumping/quadrant-affine-pumping.md)
- [reports/AgentX14GuardedShell.md](../bands/guarded-shells/guarded-shell.md)
- [reports/AgentX15CoupledDefectPacket.md](../boundaries/centre-renewal/coupled-defect-packet.md)
- [reports/AgentX16AutomaticCarryRibbon.md](../certificates/automatic-spacetime/automatic-carry-ribbon.md)
- [reports/AgentX16ForcedCarryReset.md](../automata/substitution-centres/forced-carry-reset.md)
- [reports/AgentX16NineStepAllWidths.md](../automata/substitution-centres/thue-morse-nine-step-all-width-reset.md)
- [reports/AgentX16NineStepNeutralPorts.md](../automata/substitution-centres/thue-morse-nine-step-finite-port-checks.md)
- [reports/AgentX17BranchingFoldedPump.md](../dynamics/palindrome-shadows/branching-folded-pump.md)
- [reports/AgentX17ChargeSelectedGate.md](../dynamics/palindrome-shadows/charge-selected-gate.md)
- [reports/AgentX17DoubleDefectCarryCancellation.md](../dynamics/palindrome-shadows/double-defect-carry-cancellation.md)
- [reports/AgentX17NeutralCarryGate.md](../dynamics/palindrome-shadows/neutral-carry-gate.md)
- [reports/AgentX17PalindromeShadow.md](../dynamics/palindrome-shadows/palindrome-shadow.md)
- [reports/AgentX17ProgrammableChargeGate.md](../dynamics/palindrome-shadows/programmable-charge-gate.md)
- [reports/AgentX18FourthRenewalFront.md](../boundaries/centre-renewal/fourth-renewal-front.md)
- [reports/AgentX19DualCounterSquare.md](../bands/nine-reservoirs/dual-counter-square.md)
- [reports/AgentX20IndependentDualCounter.md](../periodic/two-band-pumping/independent-dual-counter.md)
- [reports/AgentX20UniformDualPump20k.md](../periodic/two-band-pumping/uniform-dual-pump20k.md)
- [reports/AgentX21AdaptiveRadiusWindow100k.md](../certificates/palindrome-distance/adaptive-radius-window100k.md)
- [reports/AgentX21RadiusConeCertificate.md](../certificates/palindrome-distance/radius-cone-certificate.md)
- [reports/AgentX22MarkovSFTReservoir.md](../dynamics/collision-fibres/markov-sft-reservoir.md)
- [reports/AgentX22TwoStepCoalescence.md](../dynamics/collision-fibres/two-step-coalescence.md)
- [reports/AgentX22UniformMosaic20k.md](../dynamics/collision-fibres/uniform-mosaic20k.md)
- [reports/AgentX23DistributedKinkCrystal18.md](../periodic/kink-crystals/distributed-kink-crystal18.md)
- [reports/AgentX23SixSiteCrystal96.md](../periodic/kink-crystals/six-site-crystal96.md)
- [reports/AgentX24Delayed22InverseStitch.md](../dynamics/collision-fibres/delayed22-inverse-stitch.md)
- [reports/AgentX24TwoStepDecimalFiber.md](../dynamics/collision-fibres/two-step-decimal-fiber.md)
- [reports/AgentX25ClockTransducedPackets.md](../periodic/mixed-clock-packets/clock-transduced-packets.md)
- [reports/AgentX25ClockedCarryPorts.md](../periodic/mixed-clock-packets/clocked-carry-ports.md)
- [reports/AgentX25CounterpropagatingFronts.md](../periodic/mixed-clock-packets/counterpropagating-fronts.md)
- [reports/AgentX26AdversarialCentreShields.md](../bands/guarded-shells/adversarial-centre-shields.md)
- [reports/AgentX26OddCentreAllL.md](../bands/guarded-shells/odd-centre-all-l.md)
- [reports/AgentX27ParityBeacon.md](../dynamics/parity-witnesses/parity-beacon.md)
- [reports/AgentX27ParityRegeneration.md](../dynamics/parity-witnesses/even-base-parity-regeneration.md)
- [reports/AgentX27ShortBeacon.md](../dynamics/parity-witnesses/short-beacon.md)
- [reports/AgentX27ThreeDigitBeacon.md](../dynamics/parity-witnesses/three-digit-beacon.md)
- [reports/AgentX28BinaryGaugeAvalanche20k.md](../digit-carry/base-change/binary-gauge-avalanche20k.md)
- [reports/AgentX28QuaternaryGaugeShock20k.md](../digit-carry/base-change/quaternary-gauge-shock20k.md)
- [reports/AgentX29CrossPhaseEraserReservoir.md](../periodic/packet-erasers/cross-phase-eraser-reservoir.md)
- [reports/AgentX30MulticolourDipoleFibre.md](../dynamics/collision-fibres/multicolour-dipole-fibre.md)
- [reports/AgentX30PhaseSlipShadow20000.md](../periodic/cyclic-carry-crystals/phase-slip-shadow20000.md)
- [reports/AgentX30TwoBitCarryFreeFibre.md](../dynamics/collision-fibres/two-bit-carry-free-fibre.md)
- [reports/AgentX30TwoStepAntiMirrorDipoles.md](../dynamics/collision-fibres/two-step-anti-mirror-dipoles.md)
- [reports/AgentY01MaximalNineCorridorNoRepair.md](../obstructions/band-renewal/maximal-eighteen-corridor-erosion.md)
- [reports/AgentY04AppendOnlyP8NoGo.md](../obstructions/band-renewal/append-only-p8-centre-renewal-obstruction.md)
- [reports/AgentY09TwoCellOverflowCollapse.md](../obstructions/band-renewal/two-cell-overflow-bulk-collapse.md)
- [reports/AgentY12NeutralNineIrreversibility.md](../obstructions/band-renewal/neutral-nine-sector-no-return.md)
- [reports/AgentY13FirstExitRepunitRigidity.md](../dynamics/repunit-quotients/repunit-quotient-three-step-return.md)
- [reports/AgentY13X07Renewal.md](../dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md)
- [reports/AgentY15BeattyWindingCharge.md](../digit-carry/modular-charges/beatty-sheet-winding-charge.md)
- [reports/AgentY16KinkCrystalCharge.md](../digit-carry/modular-charges/period-three-kink-crystal-mod-nine-obstruction.md)
- [reports/status/decimal-existence-2026-11-10.md](../status/decimal-existence-2026-11-10.md)
- [reports/boundaries/moving-walls/certificate-format-and-wire-impossibility.md](../boundaries/moving-walls/certificate-format-and-wire-impossibility.md)
- [reports/boundaries/multiband/multi-counter-junction-format-and-obstructions.md](../boundaries/multiband/multi-counter-junction-format-and-obstructions.md)
- [reports/N06CoMovingGlider161.md](../periodic/period-eight/finite-comoving-161-site-glider.md)
- [reports/N06Pulse8TransientRegenerator.md](../periodic/period-eight/centre-pulse-transient-regenerator.md)
- [reports/N06RenormBufferedP8.md](../periodic/period-eight/buffered-orbit-renormalisation-front.md)
- [reports/N06SpatialPumpExactCores.md](../periodic/period-eight/exact-finite-core-spatial-pump.md)
- [reports/N09BackwardSafetyAutomata.md](../automata/regular-invariants/backward-safety-synthesis.md)
- [reports/N09FoldedRationalInvariant.md](../automata/regular-invariants/folded-rational-transducer.md)
- [reports/dynamics/renewal/p12-m9-dual-growth-240-step-gate.md](../dynamics/renewal/p12-m9-dual-growth-240-step-gate.md)
- [reports/bands/nested/two-level-nested-centre-format.md](../bands/nested/two-level-nested-centre-format.md)
- [reports/bands/neutral/periodic-no-cap-obstruction.md](../bands/neutral/periodic-no-cap-obstruction.md)
- [reports/Q01TStarCarrySymmetry.md](../boundaries/period12-three-cell/tstar-complement-reflection-carry-symmetry.md)
- [reports/Q01TStarCentreSymmetryGate.md](../boundaries/period12-three-cell/tstar-phase-clock-and-centre-splice-obstruction.md)
- [reports/Q03FirstContactInterface.md](../boundaries/first-contact/decimal-first-lower-half-defect-interface.md)
- [reports/Q03TStarU3FirstContact.md](../boundaries/period12-three-cell/tstar-u3-first-contact-interface-table.md)
- [reports/boundaries/periodic-ports/two-width-pumping-and-carry-gate.md](../boundaries/periodic-ports/two-width-pumping-and-carry-gate.md)
- [reports/Q31TStarCarryChargeReduction.md](../boundaries/period12-three-cell/tstar-width-independent-carry-charge-reduction.md)
- [reports/REPORT_201.md](../certificates/bounded-templates/decidability-paper.md)
- [reports/REPORT_202.md](../bands/complementary/arithmetic-conditions-paper.md)
- [reports/REPORT_203.md](../nondecimal/seal-families/exact-carries-and-decimal-obstruction-paper.md)
- [reports/REPORT_204.md](../periodic/bulk/exact-maps-and-obstructions-paper.md)
- [reports/REPORT_205.md](../boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md)
- [reports/REPORT_206.md](../obstructions/finite-centres/palindrome-conditions-and-centre-paper.md)
- [reports/REPORT_207.md](../obstructions/constant-runs/three-run-and-parity-paper.md)
- [reports/REPORT_208.md](../certificates/return-guards/satisfiability-and-thresholds-paper.md)
- [reports/REPORT_209.md](../obstructions/binary-embedding/uniform-codeblock-obstructions-paper.md)
- [reports/REPORT_210.md](../bands/protected-cores/exact-band-algebra-and-reserves-paper.md)
- [reports/REPORT_211.md](../certificates/bounded-templates/separated-runs-finite-graph-paper.md)
- [reports/REPORT_212.md](../obstructions/decimal-regular-family/base-arithmetic-and-template-paper.md)
- [reports/REPORT_213.md](../nondecimal/seal-families/known-base-constructions-and-centre-rigidity-paper.md)
- [reports/REPORT_214.md](../periodic/bulk/spatial-periods-one-through-four-paper.md)
- [reports/REPORT_215.md](../boundaries/multiband/global-residues-and-affine-run-growth-paper.md)
- [reports/REPORT_216.md](../obstructions/finite-centres/centre-abstraction-and-run-renewal-paper.md)
- [reports/REPORT_218.md](../certificates/return-guards/saturated-six-twelve-and-signed-cycles-paper.md)
- [reports/REPORT_219.md](../dynamics/two-ended-limit/global-renormalisation-and-finite-centre-paper.md)
- [reports/REPORT_220.md](../bands/constant-runs/exact-band-algebra-paper.md)
- [reports/REPORT_ABSORBING_BAND.md](../nondecimal/base13/absorbing-band-certificate.md)
- [reports/REPORT_DECIMAL_FRONTIER.md](../overview/decimal-band-frontier-2026-10-27.md)
- [reports/REPORT_LATTICE_BAND.md](../nondecimal/base9/periodic-lattice-certificate.md)
- [reports/computations/exterior-census/reachdisk-rounds-six-through-eight.md](../computations/exterior-census/reachdisk-rounds-six-through-eight.md)
- [reports/dynamics/renewal/moving-q-decrease-240-step-obstruction.md](../dynamics/renewal/moving-q-decrease-240-step-obstruction.md)
- [reports/bands/uniform/left-ends-through-period-24.md](../bands/uniform/left-ends-through-period-24.md)
- [reports/audit_2026-10-28/AUDIT_E.md](../audit_2026-10-28/AUDIT_E.md)
- [reports/audit_2026-10-28/AUDIT_F.md](../audit_2026-10-28/AUDIT_F.md)
- [reports/audit_2026-10-28/AUDIT_K1.md](../audit_2026-10-28/AUDIT_K1.md)
- [reports/audit_2026-10-28/AUDIT_N.md](../audit_2026-10-28/AUDIT_N.md)
- [reports/audit_2026-10-28/AUDIT_N16-N30.md](../audit_2026-10-28/AUDIT_N16-N30.md)
- [reports/audit_2026-10-28/AUDIT_Nseries.md](../audit_2026-10-28/AUDIT_Nseries.md)
- [reports/audit_2026-10-28/AUDIT_Q52.md](../audit_2026-10-28/AUDIT_Q52.md)
- [reports/audit_2026-10-28/AUDIT_X11-X20.md](../audit_2026-10-28/AUDIT_X11-X20.md)
- [reports/audit_2026-10-28/AUDIT_alltime_claims.md](../audit_2026-10-28/AUDIT_alltime_claims.md)
- [reports/audit_2026-10-28/FORMALIZATION_K1.md](../audit_2026-10-28/FORMALIZATION_K1.md)
- [reports/synthesis_2026-10-31/LATTICE_BOUNDARY_CORRECTION.md](../synthesis_2026-10-31/LATTICE_BOUNDARY_CORRECTION.md)
- [reports/synthesis_2026-10-31/README.md](../synthesis_2026-10-31/README.md)
- [reports/synthesis_2026-10-31/SYNTHESIS.md](../synthesis_2026-10-31/SYNTHESIS.md)
- [reports/synthesis_2026-10-31/Y13_CORRECTION.md](../synthesis_2026-10-31/Y13_CORRECTION.md)

## Sources added while this conversion was running

Integration advanced to `0686c3616223723192cb6b48dece33dfa9d79b31` before the first verification batch. The baseline inventory above remains anchored to the initial snapshot, avoiding a moving denominator. Four new result notes appeared meanwhile: `AgentX07FourStepBridges`, `AgentX07FourPairContinuation`, `RenewalSynthesis20261221`, and `X07RenewalSearch20261221`. Their new claims are not automatically included in this conversion; in particular, the four-addition bridge paper is separate from the eleven-addition theorem formalized here.

## Source assessments added during the 2026-12-23 organization

These direct-source reviews extend the existing table without changing its earlier assessments. Counts refer to source notes, not distinct theorems. A cited PAPER PROOF label can refer to another source rather than add a theorem here.

| Source | Exact coverage and remaining obligation | Registered counterparts |
| --- | --- | --- |
| [AgentX07FourStepBridges](../../results/dynamics/repunit-quotients/complement-piston-four-addition-bridges.md) | **Unmapped**: Paper proofs of two all-width four-addition guarded source families, with finite carry-cycle arguments and actual intermediate nonpalindromicity; the source explicitly makes no Lean claim. **Remaining:** Formalize both arbitrary-parameter carry-cycle bridges and their ordinary decimal realizations and phasewise nonpalindromicity. Keep finite controls separate. Indefinite composition remains undecided. | No statement-level registered counterpart asserted. |
| [HeadFilterAllFormats](../../results/obstructions/prefix-automata/head-filter-all-certificate-formats.md) | **Unmapped**: Paper scope extension of the outer-cell closed-history obstruction to formats whose outer cells become periodic; the existing census inputs remain computed in their stated domains. **Remaining:** Map the actual-ordinary-orbit outer-cell bridge and the precise eventual-periodicity hypotheses to Lean, then certify each finite census input used. The source excludes nonperiodic heads and periods above its stated bound. | No statement-level registered counterpart asserted. |
| [NeutralBandLapSearchLimits](../../results/centres/neutral-band/lap-search-limits.md) | **Computed source**: Exact capped centre-automaton layer frontiers and implementation-limit controls. The PAPER PROOF phrase cites a separate later no-go result; this note itself decides no new centre-existence question. **Remaining:** These frontier counts and implementation controls are not Lean-certified here. Any formalized computation must use the exact state encoding, trim patterns and caps. Do not create a new paper-theorem obligation merely from the cited PAPER PROOF label. | No statement-level registered counterpart asserted. |
| [P16M8CycleChargeCensus](../../results/digit-carry/cut-charge/period-16-spatial-eight-cycle-census.md) | **Unmapped**: Computed primitive-cycle charge census plus reused paper conservation argument for time periods divisible by6. No complete Lean mapping is identified by this source. **Remaining:** Formalize the exact cut-charge conservation on the stated actual columns, period-repetition consequence and finite552-cycle data. Root reachability of the unexcluded cycles remains open. | No statement-level registered counterpart asserted. |
| [PaperFourStepCentreSource](../../results/digit-carry/conservation/four-step-centre-source-cancellation.md) | **Formalized subset**: The registered package explicitly converts the full mathematical Agent3FourStepSource statement for actual ordinary segments with1010 clocks, all even-start widths and all block counts. **Remaining:** The source separately excludes computed width5 sharpness and odd-start census counts. These remain computational; the ordinary all-width cancellation theorem is already formalized. | PaperFourStepCentreSource |
| [RegularInvariantSAT](../../results/automata/regular-invariants/bounded-state-sat.md) | **Unmapped**: Computed finite-state SAT synthesis with paper format-soundness references and binary positive control. Scope is now corrected to DFA-representable invariants; arbitrary synchronized-counter languages may be nonregular. **Remaining:** Formalize the complete folded transducer/product closure and palindrome-safety checker, and certify the concrete bounded synthesis outcomes. No blanket equivalence to every counter-template format is supplied. | No statement-level registered counterpart asserted. |
| [UniformBandOpenCellsStatus](../../results/bands/uniform/open-census-cell-status.md) | **Cross-reference**: A discrepancy/status reconciliation citing prior sources; explicitly no new computation or certificate. The phrase PAPER PROOF labels an underlying cited result. **Remaining:** No independent mathematical theorem is added by this status note. Track formalization in the cited Clock01T24NoExterior, UniformBandLeftEndsT32 and underlying premise(B) sources, retaining their scopes. | No statement-level registered counterpart asserted. |
| [X07FiveReturn](../../results/dynamics/repunit-quotients/five-addition-return.md) | **Formalized subset**: The exact all-h ordinary five-step return and nonpalindromicity at times0..5 are registered Lean statements. **Remaining:** The paper-only assertion that no earlier state is guarded at a larger exponent is not identified as a Lean endpoint in this source; preserve it as a separate remaining statement. | X07FiveReturn |
| [X07FiveReturnGauge](../../results/dynamics/affine-returns/five-step-source-gauge.md) | **Formalized subset**: The explicit all-h gauge, guardedness, five-step return, phasewise nonpalindromicity, ordinary-orbit equality and residue statements are registered. **Remaining:** The further arbitrary-gauge and full compatibility-graph assertions belong to X07GaugeReturnClosure and retain paper-proof status; the explicit gauge is not the full-family theorem. | X07FiveReturnGauge |
| [X07GaugeReturnClosure](../../results/dynamics/repunit-quotients/gauge-return-closure.md) | **Formalized subset**: The explicit gauge source has a separate registered Lean proof. The universal signed-word gauge family and direct T3/T4A/T4B/T5/T11 compatibility graph are paper claims. **Remaining:** Formalize the entire arbitrary-gauge classification, valid source/predecessor conditions and complete known-family transition-graph exclusion. No all-time obstruction for other bridge families is claimed. | X07FiveReturnGauge |

## Registered-source scope reviews

These reviews compare the short result notes with their current endpoint contracts. **Registered mixed-claim source** means that a note also records a distinct computation, an unmapped mathematical statement, or a specific unfinished construction. **Registered scope reviewed** means that the named theorem is mapped and the additional wording only limits its scope or directs the reader to an already mapped companion. Neither marker asserts that an arbitrary application satisfies a conditional theorem's hypotheses. Common decimal-witness obligations remain centralized in [CURRENT_STATE](../../docs/CURRENT_STATE.md), rather than becoming a new missing theorem for every supporting note. Numerical controls stay distinct from the theorem they illustrate.

| Source | Exact coverage and remaining obligation | Registered counterparts |
| --- | --- | --- |
| [Agent116Base20Certificate](../../results/nondecimal/neutral-cycles/base-20-neutral-certificate.md) | **Registered mixed-claim source**: `Agent116.Base20.exists_lychrel20` and the template/seed endpoints prove base-20 existence. The separate Python 400-step control, its 401 template matches and its execution receipt are computations, not additional registered theorems. The reconstructed seed is not asserted to equal the omitted historical seed. | [Agent116Base20Certificate](../../lean/registry.d/Agent116Base20Certificate.json) |
| [Base6HughesNeutralCycle](../../results/nondecimal/neutral-cycles/base-six-hughes-cycle.md) | **Registered mixed-claim source**: `Base6Hughes.exists_lychrel6` proves the attributed base-6 family through the unchanged checker. The `bauto`, `cauto_fast` and relaxation-state counts/timings are separate computed tool controls. Their reproduction and the exploratory other-base survivors are not certified by the existence endpoint. | [Base6HughesNeutralCycle](../../lean/registry.d/Base6HughesNeutralCycle.json) |
| [K1Finite](../../results/boundaries/lattice-kinks/one-site-kernel-finite-checks.md) | **Registered mixed-claim source**: finite K1Kernel cell tables, `K1Kernel.step_value`, K1Charges, K1Twist and the transcribed K1Stationary graph are registered. **Remaining:** the all-length/all-site kernel theorem, realizability of modified words, the physical-step soundness of the stationary graph, and the omitted stationary residue classes `j mod 5 in {1,2,4}` are not supplied by these finite endpoints. | [K1Finite](../../lean/registry.d/K1Finite.json); [exact audit](../audit_2026-10-28/FORMALIZATION_K1.md) |
| [MovingCorridorFlux](../../results/digit-carry/conservation/moving-interval-boundary-flux.md) | **Registered scope reviewed**: `MovingCorridorFlux.ordinary_orbit_translated_flux_dvd` and `ordinary_decimal_period76_flux_dvd_three` prove the stated necessary condition; the boundary control is also registered. The phrase denying conjecture resolution is a scope limit, not an extra unformalized assertion. No returned corridor is supplied. | [MovingCorridorFlux](../../lean/registry.d/MovingCorridorFlux.json) |
| [MultiCounterJunction](../../results/boundaries/multiband/multi-counter-junction-format-and-obstructions.md) | **Registered mixed-claim source**: `lychrel_of_mcycle`, `no_raa_orbit_of_iterCert` and the base-7 `b7_m6_no_raa_orbit` witness are registered. The larger all-orbit/growth no-go certificates, stationary-seam censuses, numerical velocities and stated larger-width exclusions in this note remain computed at their exact reported caps. The separate MovingWall package supplies the p11/p12 9-wire exclusions by its own checked certificates; that does not certify every MultiCounter computation. | [MultiCounterJunction](../../lean/registry.d/MultiCounterJunction.json); [MovingWall scope](../../results/boundaries/moving-walls/certificate-format-and-wire-impossibility.md) |
| [N152LocalDomains](../../results/boundaries/seam-period-152/nonclosing-local-domains.md) | **Registered scope reviewed**: `N152LocalDomains.actual_windows_coefficient_domains`, `actual_windows_coefficient_bounds` and their first152 corollaries cover the stated physical local-domain implications. An accepted complete seam and an equivalence to an external numerical model are explicitly not claimed. The accepted-seam construction is the common N152 obligation in CURRENT_STATE, not a missing proof of these necessary constraints. | [N152LocalDomains](../../lean/registry.d/N152LocalDomains.json) |
| [N152SeedReachability](../../results/boundaries/seam-period-152/seed-disjointness-from-orbit196.md) | **Registered scope reviewed**: `N152SeedReachability.accepted_seed_orbits_disjoint196` and the exact residue endpoints cover the note. Its sentence that the decimal conjecture remains unresolved does not add an unformalized theorem. The conclusion concerns every accepted N152 seed; it does not assert that one exists. | [N152SeedReachability](../../lean/registry.d/N152SeedReachability.json) |
| [N228CycleLift](../../results/boundaries/seam-period-228/cycle-lift-scalar-compatibility.md) | **Registered scope reviewed**: `N228Construction.all456_from_first228`, `lychrel_from_first228`, the scalar-lap facts and the selected width18 mass/residue rows are all registered. Actual First228 acceptance, including edge227 to0, remains the shared application obligation in CURRENT_STATE. Necessary arithmetic compatibility is not a supplied witness or a 196-reachability theorem. | [N228CycleLift](../../lean/registry.d/N228CycleLift.json) |
| [N228LapRotation](../../results/boundaries/seam-period-228/whole-lap-root-mass-rotation.md) | **Registered scope reviewed**: `N228Construction.Rotation.class2_existence_iff_mass2`, `rotated_first228` and `rotated_width18` cover exactly the stated class2 normalization. The words denying a conjecture decision or ordinary-orbit equivalence are scope exclusions; no additional theorem is asserted. | [N228LapRotation](../../lean/registry.d/N228LapRotation.json) |
| [N228Mod11Rows](../../results/boundaries/seam-period-228/mod11-charge-rows.md) | **Registered scope reviewed**: `N228Construction.Mod11.first228_three_lap_charge_rows`, the gate-table endpoints and `first228_mod11_affine_rows` cover all stated rows and quotient bounds. The package does not claim a seam model, feasibility decision or reachability theorem. Its conditional arithmetic is complete at that scope. | [N228Mod11Rows](../../lean/registry.d/N228Mod11Rows.json) |
| [N76BoundaryControlCoverage](../../results/boundaries/seam-period-76/moving-cut-controls/actual-left-six-carry-coverage.md) | **Registered mixed-claim source**: the five endpoints prove actual-carry implications from accepted edges and the stated homogeneous prefix. The historical numerical UNSAT and CNF-coverage claims are separate evidence; no equivalence of the numerical encoding and the original physical problem follows from these implications. | [N76BoundaryControlCoverage](../../lean/registry.d/N76BoundaryControlCoverage.json) |
| [N76CycleLift](../../results/boundaries/seam-period-76/cycle-lift.md) | **Registered scope reviewed**: the first76-to-all456, ordinary-return and Lychrel implications are registered with their actual acceptance premise. No accepted Q is supplied. The common missing construction is recorded in CURRENT_STATE; the conditional theorem itself is not only partially formalized. | [N76CycleLift](../../lean/registry.d/N76CycleLift.json) |
| [N76InternalR6Separator](../../results/boundaries/seam-period-76/internal-six-twelve-separator.md) | **Registered mixed-claim source**: `N76Construction.R6Separator.no_internal_r6_separator` proves the exact 152-pin fixture exclusion from original acceptance. The separate stock-MILP numerical infeasibility is a computational observation and is not a premise of that theorem. Neither result excludes unrestricted N76 families. | [N76InternalR6Separator](../../lean/registry.d/N76InternalR6Separator.json) |
| [N76Leaf162Checked](../../results/boundaries/seam-period-76/leaf162-conditional-certificate.md) | **Registered mixed-claim source**: `N76IntervalCertificate.split_leaf_162` proves incompatibility under the listed 79 finite-domain premises, 38 Covered rows and three pins. **Remaining:** derive those premises from the actual physical seam and supply the parent partition before using this leaf for a global N76 exclusion. The compiled conditional leaf is not that missing bridge. | [N76Leaf162Checked](../../lean/registry.d/N76Leaf162Checked.json) |
| [N76WidthFourExclusion](../../results/boundaries/seam-period-76/width-exclusions/width-four-first-seven-edges.md) | **Registered mixed-claim source**: the registered finite cases and original-edge wrapper prove the complete width-four exclusion. The single numerical discovery trial is separate computational provenance, not an additional checked search. Other widths and a returning construction remain outside this exclusion. | [N76WidthFourExclusion](../../lean/registry.d/N76WidthFourExclusion.json) |
| [P8SharpShield](../../results/periodic/period-eight/sharp-160-step-shield.md) | **Registered scope reviewed**: `P8SharpShield.shield160`, `return160_iff_return8` and `sharp160_return_suffices` cover the stated shield and conditional ordinary all-time consequence. The missing actual centre satisfying the complete 160-step q8-to-q10 return is recorded in CURRENT_STATE. No return acceptance is inferred from the shield theorem. | [P8SharpShield](../../lean/registry.d/P8SharpShield.json) |
| [P8UniversalPump](../../results/periodic/period-eight/universal-insertion-and-return-criterion.md) | **Registered mixed-claim source**: the actual one-step pump and `P8UniversalPump.t240_return_suffices` are registered. **Separate proved scope:** P8SharpShield240 supplies sufficient q11/T240 protection and the corresponding complete-return equivalence; this is outside the conservative q0>=T proof and does not establish global minimality of reserve 11. **Remaining:** the distinct sharp q5/T80 threshold and the source's finite computational controls remain separate. P8SharpShield covers a different T160/q8 target. A complete returning centre is still required. | [P8UniversalPump](../../lean/registry.d/P8UniversalPump.json); [P8SharpShield](../../lean/registry.d/P8SharpShield.json); [P8SharpShield240](../../lean/registry.d/P8SharpShield240.json) and [scope](../periodic/period-eight/rec0-240-step-sharp-protection.md) |
| [PaperAdjacentOnes](../../results/obstructions/overflow-schedules/adjacent-ones-all-parameter-spatial-exclusion.md) | **Registered scope reviewed**: the all-run, all-repetition six-column obstruction is registered. Its former companion root/three-/four-/five-column counting tasks are supplied by PaperAdjacentCounts and PaperAdjacentTransferCounts. Separate finite SCC/necklace census totals remain tracked at the original source-note rows; they are not part of the exclusion theorem. | [PaperAdjacentOnes](../../lean/registry.d/PaperAdjacentOnes.json); [PaperAdjacentCounts](../../lean/registry.d/PaperAdjacentCounts.json); [PaperAdjacentTransferCounts](../../lean/registry.d/PaperAdjacentTransferCounts.json) |
| [PaperAffineRuns](../../results/dynamics/affine-returns/width-conservation-permutations.md) | **Registered scope reviewed**: the independent-orthant matrix/permutation theorem is registered. The formerly listed graph/power, finite-guard and control obligations are supplied by PaperAffineDynamics; the permutation phase and cycle-drift statements are supplied by PaperPermutationReturns. No duplicate formalization of those companion results is required. | [PaperAffineRuns](../../lean/registry.d/PaperAffineRuns.json); [PaperAffineDynamics](../../lean/registry.d/PaperAffineDynamics.json); [PaperPermutationReturns](../../lean/registry.d/PaperPermutationReturns.json) |
| [PaperAffineDynamics](../../results/dynamics/affine-returns/conserved-graph-and-finite-guards.md) | **Registered scope reviewed**: `ConservedGraph.affine_finite_guard_iff` and the ordinary-return endpoints cover the general conserved-matrix theorem. PaperPermutationReturns supplies the sharper zero-transient phase window, exact cycle-sum drift and least individual cycle lengths. Neither package claims a least global order/LCM computation; the existence and sufficiency of a positive common period are proved. | [PaperAffineDynamics](../../lean/registry.d/PaperAffineDynamics.json); [PaperPermutationReturns](../../lean/registry.d/PaperPermutationReturns.json) |
| [PaperRootFactorBasis](../../results/dynamics/root-factorization/open-root-thirteen-word-factor-basis.md) | **Registered scope reviewed**: the complete mathematical open-root factor-basis theorem, finite graph data, minimal dead words and arbitrary-length consequence are registered. The phrase remaining killing path describes the proved graph bound, not unfinished work. The weighted Aho and necklace counts stay separately listed in the original Agent12RootFactorBasis assessment. | [PaperRootFactorBasis](../../lean/registry.d/PaperRootFactorBasis.json); [original source assessment](../../results/automata/root-languages/complete-decimal-forbidden-factor-basis.md) |
| [PaperX07ShortReturns](../../results/dynamics/repunit-quotients/three-addition-return-construction.md) | **Registered scope reviewed**: `PaperX07ShortReturns.guarded_three_addition_return` covers the whole constructive source claim. Minimality/classification are supplied by PaperX07Rigidity, and next-exit exclusions by PaperX07NextExit and PaperX07Predecessors. Indefinite composition remains the common X07 construction problem, not an omitted part of this three-addition theorem. | [PaperX07ShortReturns](../../lean/registry.d/PaperX07ShortReturns.json); [PaperX07Rigidity](../../lean/registry.d/PaperX07Rigidity.json); [PaperX07NextExit](../../lean/registry.d/PaperX07NextExit.json); [PaperX07Predecessors](../../lean/registry.d/PaperX07Predecessors.json) |
| [TsatOmittedTarget](../../results/certificates/target-safety/omitted-full-target-columns.md) | **Registered mixed-claim source**: `TsatOmittedTarget.CNF.concrete_formula_satisfiable`, the exact ordinary mismatch, equality-channel table and eight-step positive control are registered. The complete Python guard regression outcomes, preserved target modes and q8/q160 added-column checks remain computed tests. A general encoder-soundness theorem and a return witness are not supplied. | [TsatOmittedTarget](../../lean/registry.d/TsatOmittedTarget.json) |
| [U5Interface](../../results/boundaries/isolated-interfaces/width-five-interface-certificate.md) | **Registered mixed-claim source**: the124-phase interface, five-cut reduction, rooted-column constraints, residue gate and width-at-most-six exclusion are registered. **Remaining:** a reachable complete exterior must satisfy the16 explicitly unprotected nongrowth phases and the physical return conditions. An arbitrary-width exterior or decimal witness cannot be inferred from the verified bulk/interface cycle. | [U5Interface](../../lean/registry.d/U5Interface.json) |
| [V3JunctionTail](../../results/bands/three-cell-junctions/right-boundary-dynamics.md) | **Registered mixed-claim source**: `V3JunctionTail.odd_splice_iff`, `even_splice_iff`, the exact tail recurrences and phase0 gauge cover the stated local dynamics. The separate complete72-phase construction remains unresolved; terminal admissibility does not supply the returned junction, remaining edges or all-time guard. | [V3JunctionTail](../../lean/registry.d/V3JunctionTail.json) |
| [V3NineRefill](../../results/boundaries/moving-wall-regeneration/coefficient-nine-entry-gates-and-refund-target.md) | **Registered mixed-claim source**: the complete refill splice and `V3NineRefill.Ordinary.ordinary_refill_step` are registered, together with scoped entry incompatibilities. **Remaining:** physical recreation of the paid refill source and a sustainable return. A one-step refund and its source gates do not provide that repeated supply. | [V3NineRefill](../../lean/registry.d/V3NineRefill.json) |
| [X07GuardBridge](../../results/dynamics/repunit-quotients/guarded-arithmetic-bridge.md) | **Registered mixed-claim source**: actual guarded quotient steps, their ordinary-orbit correspondence and the exact next-palindrome/exit criteria are registered. The note separately leaves an indefinitely composable guard-restoring return undecided. Scalar iteration after the guard fails is not justified by the bridge. | [X07GuardBridge](../../lean/registry.d/X07GuardBridge.json) |
| [X07QuotientMod11](../../results/dynamics/repunit-quotients/all-time-scalar-mod11-invariant.md) | **Registered mixed-claim source**: `X07QuotientMod11.quotientOrbit_preserves_dvd11` and `no_five_source_from_multiple11` cover the scalar invariant and exact-source exclusion. **Remaining:** the note does not settle gauge variants or unguarded physical bridges; whole-decimal applications require the actual X07 guard. The finite Python controls are separate computations. | [X07QuotientMod11](../../lean/registry.d/X07QuotientMod11.json) |
