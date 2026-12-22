# Recent paper-proof audit and formalization map

Baseline: `9959500`, December 21, 2026. This report records a targeted semantic audit of recent result notes, relevant reports, and existing Lean endpoints. The baseline contains 479 result notes; 292 mention `PAPER PROOF`. That count is a text-discovery count, not a count of independent unformalized theorems. A note may contain multiple claims, an already formalized subclaim, a finite computation, or only cite a paper lemma. The complete candidate-source inventory is in `reports/PaperProofCoverage.md`; this report does not claim a complete theorem-by-theorem review of all 292 notes.

## New formalization: exact statement coverage

| Source result | Claim formalized | Main Lean endpoints | Scope retained |
| --- | --- | --- | --- |
| `results/AgentR33P12Mod11ParityCorrection.md` | Exact alternating-sum identities for `H C reverse(H)` with odd C, and zero alternating sum for even palindromic C; literal R33 even-centre filtering counterexample for every q,k | `PaperMod11.folded_odd`, `folded_even`, `r33_even_counterexample` | The algebraic paper theorem and incorrect-pruning counterexample. The incidental physical-realizability control and numerical runs are not included. |
| `results/S42BandParityMod11.md` | Necessary-and-sufficient zero mod-11 gates on all independent q,k, for both band parities; even centres are unrestricted | `PaperMod11.rooted_even_centre`, `all_widths_odd_band_iff`, `all_widths_even_band_iff` | Exact literal words; the theorem does not assert carry closure or a physical seam return. |
| `results/S42PhaseProgressionMod11.md` | Exact gates on k=k0+d*n, with odd/even band and odd/even increment; charge cancellation only when d is nonzero modulo 11 | `PaperMod11.progression_odd_band_even_increment`, `progression_odd_band_odd_increment`, `progression_even_band`, `increment_nonmultiple_eleven` | Every natural progression parameter. Includes an explicit d=11 counterexample to enforcing zero band charge. |
| `results/N09P12DualGrowth240Gate.md`, `reports/N09P12DualGrowth240Gate.md` | Signed return gains, unique integer parameterization, first positive two-band clock and its unique vector | `PaperLength.n09_clocked_numeric_return`, `n09_parameterization`, `n09_first_positive_clock`, `n09_positive_clock_240_unique` | Uses the existing ordinary numeric `Agent120.Neutral.orbit`, actual digit pairwords, the stated phasewise physical overflow clock, and exact literal endpoint equality. A single return already implies the gates, so the result covers the paper's universal-counter hypothesis. No return is asserted to exist. |
| `results/Z45GrowingSeamLengthLedger.md` | A 30-digit gain with k increasing by 5 forces both seam-extension words to be empty | `PaperLength.z45_seam_length`, `z45_numeric_seam_length` | Fixed C, fixed q, length-three U, and the literal concatenated target. Other growth allocations are not excluded. |
| `results/Z45RootedCutShiftObstruction.md` | The 22-column shifted W9 window disagrees with every spatial phase at coefficient 12; moving only the inner cut changes the span | `PaperLength.z45_shifted_window_mismatch`, `z45_inner_cut_span` | Nonempty repeated W9 band, unchanged B34 and q. The empty-band case is excluded explicitly because it has no physical window to shift. |
| `results/AgentY13X07Renewal.md`, report Sections 2–3 | Full eleven-addition exponent-doubling existence for every even h≥42, with actual guarded input, first exit, exact numeric endpoint, and nonpalindromicity through both endpoints; all row transitions for arbitrary X/Y strings | `PaperX07Renewal.guarded_eleven_addition_doubling`, `row_step`, `source_factorization`, `source_all_nonpal` | No source mapping or numeric step is assumed. The explicit source subclass u zeroes / v / u zeroes covers every claimed even width. The separate three-addition classification, shortest-return minimality and next-exit exclusions remain outside this package. |

The modules reuse `Agent2Exterior.alternatingSum`, `Agent2Exterior.paritySign`, `LatticeBand.rp`, the ordinary numeric orbit, and existing list algebra. They do not introduce an alternative reverse-add definition. Local `lake build` compilation is used during development; repository-wide rule checks, kernel replay, and the endpoint axiom audit must be recorded by the final integration run before publication.

## Existing coverage that must not be mistaken for a full paper conversion

| Candidate source | Existing endpoint coverage | Still outside that coverage |
| --- | --- | --- |
| `Agent9F1MinimalDFA` | `F1Semigroup`: `F1.reachable_relations_434`, `F1.minimal_dfa_241`, `F1.minimal_dfa_241_spec` | Separate numerical controls need not be reproduced as new theorem results. |
| `Agent9F1AllPeriodRecurrence` | `F1.recurrence`, `F1.recurrence_n`, `F1.initial_values` | The additional formal generating-function identity and minimal-order Hankel argument are not endpoints of `F1Recurrence.lean`. A recurrence endpoint alone does not cover every statement in the note. |
| `Agent9F1PowerClosure` | `F1.power_closure`, `F1.nilpotency_histogram` | The note also gives Burnside/Mobius necklace formulas; these must be mapped separately. |
| `Agent9F1Periods3360` | The 434-state semigroup is already formalized | The separate all-p mod-9 binary-carry-word counting formulas are not the same theorem as power closure or the recurrence. |
| `E2ExtremeUniformIsolation` | Existing `ExtremeUniformIsolation10` plus new `PaperExtremeIsolation` now cover the unique closed predecessor trajectories in every base, with exact equivalence to the decimal checker. | Physical-root unreachability and the separate decimal census remain outside the new all-base theorem. |
| `Agent5P12AllPhaseKernel` and related K1 local claims | `K1Finite` checks selected concrete lengths, phases and local equations | Its own result note explicitly excludes the all-length/all-site kernel theorem and the graph-to-actual-step soundness bridge. Do not relabel the whole original paper. |
| `MovingWallFormatAndWireNoGo` | Format soundness, base-9/13 controls and specified p11/p12 9-wire obstructions | The mixed-label note additionally contains paper/computed W0, rec0 and mod-9 flux results. Each requires separate endpoint mapping. |
| `NestedBand` | Format soundness, base-9 controls and specified stationary 9-wire no-go results | Other computational exclusions or paper generalizations in the mixed-label note are not automatically included. |

## Refuted or corrected statements

1. **X11 rotation-sheet edge specification.** `reports/audit_2026-10-28/AUDIT_X11-X20.md` identifies the omitted endpoint carry condition `c_n=gamma`. Without it, the written conditions accept 98 -> 87 and 21 -> 133 even though the true successors are 187 and 33. The legitimate corrected target is in `results/AgentV05X11EndpointCarryCorrection.md`. The original unconditional theorem should not be translated as stated. This does not refute X11's separate finite numerical replay.

2. **Y13 broad repunit interval lemma.** `reports/synthesis_2026-10-31/Y13_CORRECTION.md` records h=2, k=3, q=111: 99*111=10989=999*11 is not a palindrome. The algebraic equality omitted the factor `(10^h-1)/(10^g-1)`. The narrow charge-2 first-exit assertion is not refuted by this example; the old argument does not establish it. The current repaired report gives a different argument about actual exits and must be assessed separately. Do not reuse the old broad implication.

3. **Q39 odd-centre filter used on even centres.** R33 and S42 provide the parity correction. The new `r33_even_counterexample` proves the residue-zero example for all q,k while both inappropriate odd-centre equations fail. A formalization preserving the old unconditional pruning rule would be false.

4. **W30 arbitrary-label safety inference.** `reports/audit_2026-10-28/AUDIT_alltime_claims.md` constructs a physically realizable all-length family reaching a palindrome after one step. This refutes the stronger inference that arbitrary-overflow closed interior state sets are automatically nonpalindromic. It does not refute W30's stated conditional closure result. The source counterexample itself remains a separate formalization candidate.

5. **Odd powers-of-two g=01 proposal.** `results/Agent10F2G01OddExponentCounterexample.md` supplies a computed counterexample at base 2^17. This is distinct from the paper family b=3*2^k-4. Those families must not be conflated in the coverage map.

## Substantial unconverted recent clusters

The following are real remaining work, not presumed invalid because they are not formalized. A word such as “universal” often quantifies over input widths rather than over time.

| Cluster | Representative sources | Formalization obligation |
| --- | --- | --- |
| All-base position-automaton root classifications | Agent10F2G01InfiniteFamily; Agent16F2Base4RootClassification; Agent16F2ParametricRootFamily; Agent12 first-column families | Exact all-parameter arithmetic and carry-word completeness, with a bridge to the existing position automaton. |
| Arbitrary-width collision fibres | Agent5P12ExponentialFiber; AgentW19UniversalContextErasure; AgentW13FourStepPhaseLift; AgentX02BinaryFunnel | Uniform carry boundaries, actual digit realization, distinctness/counting, and equality of the claimed numeric iterates. Checking finitely many masks is insufficient. |
| Regular-language and automaton certificate formats | AgentN02RegularCentreFormat; AgentN04FoldedRegularInvariant; AgentN07FoldedRegularSafety; N09BackwardSafetyAutomata | Concrete transducer semantics and language operations. A generic invariant-induction lemma alone is not a full conversion of these papers. |
| Substitution and spatial hierarchy proofs | AgentN03MorphicBranchBand; AgentN15DyadicFoldedCarry; Agent13TernaryOverflowObstruction | Factor-language completeness and uniform local-to-global carry arguments. |
| Repunit/piston arithmetic | AgentX07RepunitQuotient; AgentX07ComplementPistonProof; AgentX07NinePiston | Padded reversal identities, true numeric digit widths and guard-preserving scalar recurrence; use the current corrections around first exit. |
| Finite-kernel all-width port and shielding theorems | T02FullBandPortCriterion; S40RootedNumericNonpalindromeGuard; AgentN10UniversalPumpLemma | A verified Boolean kernel plus theorem connecting every accepted local state and arbitrary centre to actual numeric reverse-add. |
| Charge, parity and flux kernels | Agent3CentreBoundaryFlux; Agent3TimeVaryCarryNoGo; Agent3SpatialWeightsMod198; AgentS12EvenCentre101Projection; AgentS38OddCentreEndpointMoment | Exact arithmetic identities and quantified completeness of finite matrix/rank certificates, with physical centre parity retained. |
| Broad return no-go arguments | T12NoTemplateReturn; T02MovingQDecreaseObstruction; P8SccLatticesNoCentreAllPeriods | Valid formal versions of every cited finite computation, erosion lemma and all-time quantifier; no blanket conversion from a source label. |

No decimal Lychrel number follows from the new modular and length obstructions or the X07 eleven-addition return. The X07 theorem proves an entire symbolic family of guarded returns, including the constructive input bridge; it does not prove that those returns can be repeated indefinitely. See `reports/PaperX07Renewal.md` for the exact source-to-endpoint map.
