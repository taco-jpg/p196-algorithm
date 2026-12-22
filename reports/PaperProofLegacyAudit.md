# Legacy paper-proof coverage audit

Scope: the 20 reports listed in the final section of `RESULTS.md` at baseline
`9959500fc224934d808725feff52f5175b6bdf1d`. This inventory covers those reports,
not the hundreds of later `results/` notes. A report title is not a theorem count.
Repeated claims are grouped below; importing an existing result is preferable to
reproving it. “Open” means this audit has not matched the complete paper statement
to a registered Lean endpoint. It does not mean no relevant supporting lemma exists.
Computed finite replays are not proofs of the corresponding unbounded statement.

## Completed missing statements in this change

`P196.Paper213.CenterItinerary` closes REPORT_213 §5's missing bridge from the
actual four `Agent120.Neutral.norm` computations, exact complete carry words,
and prescribed insertion/return alignment to the existing integer equation
solver. Its endpoint states the exact parameter iff, with a checked base-26
positive witness. `P196.Paper213.Representation` formalizes §6's prescribed
transplanted columns and §7's neutral-symbol counting obstruction for arbitrary
interleavings of fixed blocks and nonneutral constant runs.

`P196.PaperLowCenters` proves REPORT_206's recurring-low-center theorem for
every ordinary positive integer orbit, with the stated six-step, odd-width
five-step, and saturated-run `5r+6` bounds. Its actual central-ancestry bridge
prevents an extinct run from being silently replaced by a new center run.
The complete arithmetic schedule hypotheses are derived from actual carries,
center inequalities, width parity, and the existing width potentials.

`P196.PaperPureProfiles` completes REPORT_202 §§1–3: arbitrary-base nonneutral
refolding, the complete pure-to-pure iff including all boundary cases and the
neutral exception, the exact affine first-exit formula, and the sharp
`ceil(log2 b)` escape bound. Canonical four-digit integer witnesses attain the
bound for every base at least three; the decimal witness is `1980` and the bound
is four. General recurrent-bulk arithmetic in REPORT_202 §4 and the regular
reset family in §5 are covered by the separate packages described below.

`P196.PaperAffineRuns` completes REPORT_205 Theorem C and REPORT_215 §6
equations (32)/(34). Actual positive ordinary template returns supply the
canonical width bound; independent variation forces nonnegative entries,
weighted column conservation and the offset bound. Unbounded returned
coordinates force an explicit weight-preserving permutation, and ordered
persistence forces a translation. `P196.PaperAffineDynamics` now proves the
general transient graph classification, exact matrix-power periodicity from
time r, the derived finite signed guard iff, and all three source control
examples. `P196.PaperPermutationReturns` completes REPORT_205 C.1's exact
phase formula, zero-transient finite guard iff, and full cycle-drift
classification, with least individual cycle lengths and ordinary numeric
corollaries retaining the local intermediate-step obligation. Simple cycle
sums are scoped to a global permutation: constant transient inputs contribute
to the general matrix drift. `PaperLeastCyclePeriods` now derives the actual least lcm, exact eventual matrix period iff, genuine global linear permutation order, and all ordinary finite-guard specializations at that least period.

`P196.PaperThreeRun` completes REPORT_207 207.1–207.2: maximal-run decomposition,
all seven exact carry cases with boundary widths, the complete successor
survivor iff, second-step escape, the canonical ordinary-integer bridge,
every-three-state recurrence, exact floor(N/3) counting, unshifted lower-density
one-third inequalities, and eventual three-run-template exclusion. Its literal
47770/1990/158 controls also formalize 207.5, including profiles, carry words,
and first palindrome times. Density optimality and separated-return exclusion
remain unclaimed.

`P196.PaperRegularFamily` completes REPORT_202 §5, REPORT_203's regular
cycle/reset theorems, and REPORT_212 §4 / Appendix A. All-base literal word
normalization, every boundary case, the ordinary numeric bridge, arbitrary
power-of-two growing returns and all-time palindrome avoidance, exact
clean-reset iff, first non-power-base overshoot, and the decimal controls are
formalized. REPORT_212's separate sixteen-step uniform-fixed-time nonreturn
is completed by `PaperRegularNoReturn` below.

`P196.PaperBulkArithmetic` completes REPORT_202 §4 and REPORT_212 §3.
Actual quotient carries prove all constant-run cases, both reflection
alignments, and a one-position boundary reserve per end per step, including
neutral encounters. The ordinary canonical orbit bridge derives the scalar
path from the initial run. Full recurrence iff, gcd reduction, exact least
labeled/unordered orders, all-time labeled return divisibility, the
power-of-two obstruction for `b-1`, and every displayed base comparison are
proved. These are necessary bulk conditions for finite-word returns;
returning interfaces and decimal Lychrel existence are not inferred.

`P196.PaperRegularNoReturn` completes REPORT_212 §2. Every literal digit
row and complete carry word through time sixteen is proved uniformly in
the parameter. Actual ordinary zero-band propagation, canonical width
uniqueness, and the target's isolated-zero profile then prove the original
bound `max(20,2*m-22)` and the stated sharper `max(20,2*m-23)`, including
the no-unbounded-parameter-return corollary and explicit integer formulas.
The theorem concerns this specific family and permits return times that
depend on the initial parameter.

`P196.PaperRunRewrite` completes REPORT_205 D1–D2. Arbitrary positive run
decompositions, singleton and neutral runs, both directional carry scans,
both actual overflow cases, every displayed interface formula and exact
output width are proved with the existing normalizer. The ordinary bridge
derives all bounds and symmetry from canonical integers. The full D2
family has positive canonical realizations for every positive length and
the exact `9` versus `18` neutral-run outputs. Equal-width ordinary
counterexamples refute every bounded-radius rule, even with the absolute
index supplied. D3's isolation and the subsequent dynamics are tracked separately below.

`P196.PaperIsolatedInterfaces` now completes REPORT_205 D3 and its finite
isolation condition. It constructs unique directional carries, derives
translation/reflection covariance and reflected return velocity, and
proves the exact support bounds. The full zero-extension bridge includes
overflow endpoints; the itinerary comes from actual ordinary additions.
Initial literal agreement and `2m+3` gap margins force all later matching
with three reset symbols retained. D4–D5 are completed by PaperInterfaceGrowth and D7 by PaperInterfaceSymmetry; D6 remains separate.

The existing base-11/17/26 certificates and the old equation-only rigidity theorem
remain unchanged. None of these results proves decimal Lychrel existence.

## Claim-by-claim map of the listed reports

| Source and paper claims | Existing complete formal coverage | Missing or separate obligations |
|---|---|---|
| REPORT_201, 201.1 exact raw template links | Original `Agent2SaturatedProfile/TemplateStep` formulas | Preserve exact original checker semantics in any new bounded graph construction. |
| REPORT_201, 201.2 finite control graph; 201.4 closed-walk bound; 201.5 finite decision | Related certificate accounting and exterior escape theorems exist. | Open: complete graph enumeration, correspondence, stated witness bound, and decision procedure as one theorem. |
| REPORT_201, 201.5a empty blocks | PaperTemplateCaps proves the symbolic low-phase interface and high-phase exterior obstructions for every original phase and trim. Every accepted original certificate has a nonempty finite block; all-empty and zero-cap classes are rejected for every period and threshold. | Complete against the unchanged Agent109.Cert.check; no abstract graph-edge assumption or finite parameter sampling. |
| REPORT_201, 201.3 cyclic thresholds | `CertificateBounds208/BoundSynthesis`, `Agent205InterfaceGrowth/CyclicGuards`, `Agent218CertificateAudit/ThresholdFeasibility` | Reuse these results; do not create duplicate threshold criteria. |
| REPORT_201, 201.6 general bounded uniform-translation templates | Generic affine normalization/return modules and the new exact finite arithmetic procedure exist. | Open: complete uniform affine-word edge/safety generation, finite graph bounds and both infinite-orbit directions. |
| REPORT_201, 201.7 finite arithmetic graph | PaperFiniteArithmetic proves the exact binary-vector/integrality graph for arbitrary signed integer matrices and right-hand sides, the duplicate-free product box and its invariant bound, both solution/path directions, loop-free paths shorter than the state count, and the stated2^R solution bound. Its executable equality, literal slack-matrix inequality and full Boolean-formula decisions are proved sound and complete. | Complete, including negative coefficients/right-hand sides, zero dimensions, empty accepting paths, strict and negated inequalities and empty/nested Boolean combinations. No supplied cutoff, external arithmetic oracle, practical complexity claim or larger template-graph theorem. |
| REPORT_201, 201.8 independent cap obstruction | PaperTemplateCaps uses the unique positive Reduced maximal-run decomposition to define the exact independent cap, retaining every run symbol. For every K>=2, canonical positive all-5 integers of widths K and K+1 have identical capped10 profiles but unequal capped actual successors1,2^(n-1),1. Both exact ordinary orbit2 values are palindromes; no deterministic successor on capped descriptions or expanded words agrees with all positive integer steps. | Complete all-K source counterexample, with explicit realizations and actual normalization/folding derived. The cap is a uniquely characterized mathematical operation, not a claimed executable implementation. No undecidability or decimal Lychrel conclusion. |
| REPORT_202, §§1–3 nonneutral refolding, pure-to-pure transitions, sharp general-base escape | Newly covered by `PaperPureProfiles`: complete actual refolding, `pure_successor_repetition_iff`, `pattern_successor`, `pure_overflow_exits`, `three_constant_positions_exit`, `first_exit_formula`, `ordinary_logarithmic_escape`, and `ordinary_sharpness`. `ceilingLog2_spec` identifies the exact least-power threshold; `decimal_sharp_seed` identifies the ordinary witness as `1980`. | The universal classification, exact exit formula, bound, and all-base ordinary sharpness witnesses are complete. Base 2 emptiness is explicit. No broad bulk-band obstruction is inferred. |
| REPORT_202, §§4–5 recurrent bulk arithmetic and regular doubling/reset forces power-of-two base | `PaperBulkArithmetic` completes §4: actual constant-run normalization/refolding and iterated ordinary boundary reserves, full recurrent-symbol iff, exact gcd/order criteria, existence iff `b-1` is not a power of two, every displayed base alphabet/primitive-period comparison, and decimal all-time return restrictions. It agrees with the existing decimal phase module. `PaperRegularFamily` completes §5's actual all-base transition tables, arbitrary-power-of-two ordinary growing return and Lychrel family, clean-reset iff, first overshoot, and decimal terminating control. | Both sections complete at their stated scopes. Bulk arithmetic alone supplies necessary finite-word compatibility and does not construct returning interfaces. |
| REPORT_203, carry-neutral insertion and base-11/17/26 returns | Neutral checker soundness and certificates in `Agent213KnownBaseMechanisms`; generic neutral normalization in `Agent120NeutralBandCalibration`. | Check literal family equivalence before calling all of the report covered. |
| REPORT_203, R/O/C regular family, reset restriction, decimal overshoot | `PaperRegularFamily` proves the literal source family and complete carry tables for arbitrary bases and run lengths, every power-of-two growing ordinary cycle and all-time nonpalindromicity, exact reset iff, first strict overshoot outside the four regular families, and the decimal 10998900 counterexample with first palindrome time ten. | Complete regular-family claims; source notation V/U/H is P/Q with the documented parameter shifts. No later-excursion or general decimal-existence conclusion. |
| REPORT_203, F/G/H critical symbols and sporadic centers | Neutral propagation primitive exists; Paper213 supplies neutral representation count and selected center itinerary. | The counted representation theorem is now covered in its stated bounded-block scope; other carry schedules remain outside it. |
| REPORT_204, 1–3 periodic block maps, arbitrary-period anchored fixed points, full period-two bulk cycles | `PaperBulkFixedPoints` proves the arbitrary-period aligned fixed-point full iff. `PaperTwoCell` proves all-base two-cell carry existence, nonneutral uniqueness, exact normalization, overflow collapse, uniform invariance, and the returning-cycle obstruction. `PaperTwoCell.DecimalCycles` classifies all 90 nonuniform recurrent decimal rows into exactly three ten-cycles and two thirty-cycles, with actual carry edges and arbitrary-length return divisibility. | Covered fixed-point iff and nonuniform two-cell temporal classification. PaperUniformCycles completes the five uniform decimal cycles, including neutral nine, with actual edges and all-time return divisibility. General arbitrary-period cyclic carry correspondence remains separate. Overlaps REPORT_214 §§2–4. |
| REPORT_204, 4–5 finite-template period-two obstruction and mixed-carry necessity | `PaperMixedCarries` completes Theorem 5 for arbitrary periods and rotation/reflection returns, deriving uniformity from actual cyclic carries and the exact difference maps. It also proves the twenty-actual-step uniform-bulk bound with the real ordinary clock. | Theorem 4 quantified constant-piece bound remains open. Persistent-bulk equations outside moving interfaces are retained. |
| REPORT_204, 6–8 period-three/four examples, width accounting, failed embeddings | PaperBulkExamples gives all three literal actual cyclic carry tables at every time, exact least temporal/spatial periods, the actual ordinary width gate and count-compatible24/16/20 schedules, both failed numeric embeddings with exact widths and first clock mismatches, and the21110 palindrome control. | No complete period3/4 classification or finite realization follows. The separate gcd illustration is not a registered endpoint; thousand-step observations are not used as proofs. |
| REPORT_205, A multiband charge | PaperMultiBand proves the complete actual bookkeeping and signed suffix congruences. PaperAdjacentModuli derives the exact source adjacent-interface gcd vector D_j, divisibility of every signed gain, six-phase period, overflow divisible18, and Gamma=2*sum(gains). Initial ordinary realization derives2*Gamma<=m. All distinct adjacent labels in the specified six-symbol alphabet yield the3/9 classification, the rounded36*ceil(sum(D_j)/9) bound,36*ceil(r/3), alternating36r and complementary72. | Complete at the stated necessary-condition scope, including repeated nonadjacent labels and exact signed gains. No bound attainability, accepted safe cycle or decimal Lychrel witness is claimed. The complete REPORT_215 scope is mapped separately below. |
| REPORT_205, B and B.1 cyclic guard elimination | `Agent205InterfaceGrowth/CyclicGuards` and `CertificateBounds208` | Already formalized; B.2 negative local increments are permitted by the generic signed-increment theorem. |
| REPORT_205, C/C.1 affine independent-run return and permutation guards | `PaperAffineRuns` proves all of Theorem C: ordinary width bridge, nonnegative matrix, mirrored column basis, permutation under either unbounded iteration or diagonal outputs, and ordered translation. `PaperPermutationReturns` proves the full phase formula, invariant drift, sharper zero-transient finite guard iff, divergence iff, exact least-cycle sum formula, and actual ordinary-return/intermediate-step corollaries. | C and C.1 completed. Concrete templates, certification of their guards and congruences, and local palindrome-avoidance proofs remain required for any application. Overlaps REPORT_215 §6. |
| REPORT_205, D1–D2 exact finite run rewrite and carry memory | `PaperRunRewrite` proves the entire bounded symmetric-word rewrite for arbitrary positive run decompositions, actual directional carries/overflow, singleton and neutral cases, all explicit interface specializations, full word accounting, and original ordinary-step compatibility. The complete positive-length D2 family has canonical positive integer realizations, zero overflow, exact successor words, and the formal all-radius geometric-locality obstruction at equal width/index. | D1 and D2 complete, including odd-center realizability. No symbolic carry itinerary or weakened standalone recurrence is substituted. |
| REPORT_205, D3 exact reflection/translation law and quantitative isolation | `PaperIsolatedInterfaces` constructs and proves unique the actual directional carries, derives both mode support intervals, arbitrary-itinerary covariance and reflected velocity, and gives the complete actual finite/ordinary bridge. Its `ordinary_isolation` derives future matching from initial literal agreement and `2m+3` reset margins, retaining three reset symbols around the evolved core. | D3 and its stated sufficient finite isolation condition complete. The clock is extracted from actual ordinary additions; no future matching or freely chosen carry recurrence is assumed. |
| REPORT_205, D4–D5 repeated/homogeneous interface growth | PaperInterfaceGrowth derives actual canonical cut displacements from literal ordinary isolation traces and complete-run decompositions. Initial2m+3 margins construct the traces. D4 allows independent bounded pieces with only their lengths fixed; D5 derives both internal drift signs, all five-run consequences, and the actual literal three-run vector(v,O-2v,v). | Complete with the source return, homogeneous-profile, complete-run, fixed-piece-length and isolation hypotheses preserved. Strict three-run growth forces0<v,2v<O,O>=3; repeated equal interfaces force zero total enclosed drift. No supplied drift equation, guessed clock or global profile recurrence replaces the ordinary bridge. |
| REPORT_205, D6 finite interface dictionary | PaperInterfaceDictionary constructs canonical first/last-departure cores, exact reconstruction and unique shifts, the duplicate-free oriented cover of size2*sum(19^k), and the p-phase cover plus one absorbing escape state. Its finite record decoder performs the actual unique-carry update; width escape is exact. Original isolated ordinary transitions agree, with recorded shift equal to target cut minus source cut. Complementary six/two cycles and odd-tail return exclusion are proved. | Complete with the supplied finite core cap, distinct cyclic non9 tail phases and finite isolation retained. The counted list is a cover of normalized states, not an equality with their number; no universal width cap or compatible growing finite template is claimed. |
| REPORT_205, D7 complement-reflection zero inner growth | PaperInterfaceSymmetry proves actual carry complementation, full-itinerary covariance, canonical distinct-tail cuts and translation rigidity, 2v=O, odd-overflow exclusion, and sharp CR=S1. Actual paired-template returns derive the profile displacement and width identity, then H'=H and DeltaG=O/2. | Complete with explicit finite isolation: either quantitative2m+3 initial margins and returned-core containment, or a phase-by-phase trace of literal actual source/target windows and complete-core containment. No supplied drift equation or global profile recurrence replaces that bridge. No return existence is claimed. |
| REPORT_206, §2 palindrome criterion and §6 erosion lemma | `Foundations/LychrelDigitSums`, `Agent1PeriodicEighteenReturn/RunAncestry`, `Drafts/Agent7RunPopulationRenewal/AncestryExtinction` | Existing results; no duplicate formalization needed. |
| REPORT_206, §3.5 high-center inequalities; §§4–5 carry frequency and escape; §6.3 finite high-center lifetime; §7 recurring low centers | Newly covered by `PaperLowCenters`: `high_center_step`, `four_step_nonoverflow`, `five_step_overflow`, `center_eighteen_exit_bound`, `high_center_six_bound`, `high_odd_center_five_bound`, `saturated_center_low_bound`, and `ordinary_low_centers_recur`; ordinary canonical integer endpoints also prove all three numerical bounds. | The broad recurrence, stated six/five-step and 5r+6 bounds, permanent-high-center obstruction, and odd low middle-digit corollary are complete. §3's separate exact case formulas are not individually exposed by these endpoints. |
| REPORT_206, §§8–9 stronger-claim counterexamples and isolated-center one-step safety | The general next-palindrome criterion already exists. | Check exact witness computations; the special criterion should be a corollary, not a new incompatible semantics. |
| REPORT_207, 207.1–207.2 three-run escape and orbit/template consequences | `PaperThreeRun` derives maximal-run decomposition, proves all seven exact carry cases and boundary widths, gives `three_survivor_iff` and `ordinary_two_step_escape`, and proves actual every-three-state visits, literal duplicate-free visit counts at least floor(N/3), unshifted lower density at least one third, and `no_eventual_three_run_orbit`. | Complete universal statements at full ordinary/canonical semantics. No claim of density optimality, exclusion based only on long-band count, or obstruction at separated return times. |
| REPORT_207, 207.3–207.4 parity/asymmetry and consecutive-even profiles | `PaperEvenProfiles` proves per-column no-overflow parity/asymmetry equivalence, consecutive-even-profile palindromicity for actual integers, and the exact overflow/odd-exterior predecessor restriction. Its actual orbit counts and canonical decimal lengths give E ≤ growth and 2E ≤ period under the stated endpoint phase repetition. | Complete universal claims in §§4–5; exact actual-width and canonical-representation bridges included. Overlaps REPORT_220 Theorem 5. No three-run escape classification or template witness is claimed. |
| REPORT_207, 207.5 sharp examples | `PaperThreeRun.one_step_bound_sharp`, `width_five_bound_sharp`, and `isolated_even_control` kernel-check exact ordinary segments, complete profiles, run counts, all three 158 carry words, and first palindrome times. | The two-step and width-five sharpness controls and isolated-even example are complete. The report's unrelated 1000-step consistency replays are not used as proofs. |
| REPORT_208, §4.1 checker feasibility; §5.2 interface length ≥3 | `CertificateBounds208` and `CertificateInterface208` | Already formalized. |
| REPORT_208, §4.2 componentwise least bounds, sharp2P ceiling and correlated-domain obstruction | PaperCyclicMinima derives the feasible componentwise minimum from existing rotated prefix-deficit reserves, the sharp ceiling for every positive period, and exact actual lap drift with arbitrary correlated auxiliary domains. Natural minima fill the unchanged original checker, whose local minus2 gain floors are derived from its gamma/trim definitions. | Complete: exact original-checker acceptance iff the structural cycle and nonnegative totals, both bounds at most2P, and componentwise domination by every competing accepted choice. Sharpness is abstract gain data; no structural realization or decimal witness is supplied. |
| REPORT_208, §6 signed transfers | PaperSignedPadding proves both actual normalizer identities, full four-coordinate raw/clock/safety covariance, and computable unique maximal exterior/interface/paired-center stripping, including empty and singleton cores. Literal signed links derive canonical nonnegative trims and the exact gain coboundaries. Telescoping and original bound synthesis give unchanged-checker acceptance at exactly the same period and with exactly both signed gains; the reverse adapter and canonical interface>=3 are proved. | Complete for every legal bounded complementary-phase cycle in the source fixed-order padding relation. No symmetry or numeric realization is added to covariance/canonicalization. No phase9, band swap/disappearance, periodic-bulk relaxation or accepting decimal witness is claimed. |
| REPORT_208, §7 independent phases | PaperIndependentPhases specializes the actual multiband normalization to both independent phases, exact raw blocks and palindrome iff. Its finite cyclic list checker preserves all literal trims, original lower-bound inequalities and actual ordinary representations from an explicit first realization. The complete displayed family is positively realizable, outside every legal complementary template, has actual first output ends0/1, and reaches a palindrome on its second addition for all G,H>=2, including residual length1 cases. | Complete mathematical source scope and the displayed seed's first two additions. The separate1000-step numerical control, automatic admissibility for arbitrary independent-phase certificates, and existence of an accepted cycle are not asserted. |
| REPORT_209, §§3–6 arbitrary-time constant bands, binary reference, finite block-code obstruction, charge condition | Existing arithmetic/carry and binary certificate modules are supporting facts. | Open: exact uniform-block-code theorem and all degenerate parameter cases. |
| REPORT_210, §§2–4 carry/run/interface algebra and bulk phases | Many primitives in `Agent120NeutralBandCalibration`, original `TemplateStep`, `Agent105NormalizeReview`, and decimal phase module. | Whole-word boundaries and critical-symbol cases must be matched exactly, not inferred from titles. |
| REPORT_210, §§5–7 improved reserves, interface-free closure, finite-horizon families | Generic protected-band and palindrome results exist. | Open: sharper 3/2 and 5/3 erosion budgets, with exceptional phases and exact quantifiers; finite families are not infinite orbits. |
| REPORT_211, §§2–4 separated-band transition/finite graph/cycle criterion/witness bound | Full next-palindrome criterion exists. | Open: complete graph abstraction and both necessity/sufficiency directions with padding guards. |
| REPORT_211, §§5–6 short interfaces every three phases, sharp two-transition example, clipping/residue obstruction | No complete registered match established. | Open: universal short-interface claim and exact parameterized quotient counterexample. |
| REPORT_212, §2 decimal dyadic family has no uniform fixed-time return | `PaperRegularNoReturn` completes the sixteen universal literal digit transitions, complete actual carry words and overflow itinerary, canonical representations, exact polynomial values, actual zero-interval propagation, target isolated-zero contradiction, and the full quantified original/sharper nonreturn bounds. Public endpoints include `decimal_uniform_fixed_time_no_return`, `explicit_integer_no_return`, `sharper_fixed_time_no_return`, and `no_unbounded_fixed_return`. | Complete at the stated fixed-time, unbounded-parameter scope. A time depending on the parameter, individual-seed eventual behavior, other templates, and decimal Lychrel existence are not excluded. |
| REPORT_212, §§3–4 and Appendix A regular general-base arithmetic | `PaperBulkArithmetic` completes §3's actual local carries, exact overflow/no-overflow boundary conditions, derived ordinary protected-band scalar path, full recurrence and least labeled/unordered period classification, and all displayed base comparisons. `PaperRegularFamily` completes §4 / Appendix A: literal W/P/Q formulas, base-two and 4a threshold cases, both overshoot middle carries, all-base clean-reset iff, arbitrary-power-of-two actual ordinary return and all-time nonpalindromicity, and the exact fifth decimal word. | Sections 3–4 and the regular-family appendix are complete. §2 is covered separately by `PaperRegularNoReturn`. Sporadic literal source-family comparison remains at its existing certificate scope. |
| REPORT_213, §§2–4 neutral reduction and base-11/17/26 certificates | `Agent213KnownBaseMechanisms/KnownBases`, `Agent120NeutralBandCalibration` | Already covered at the registered certificate scope. |
| REPORT_213, §5 complete selected center itinerary | Previously only `Agent213.center_rigidity` assuming six Int equations | Newly covered by `Paper213.itinerary_iff` and `decimal_itinerary_impossible`; actual normalization and full carries are hypotheses. |
| REPORT_213, §6 two specified literal transplants | Previously paper-only | Newly covered by `Paper213.transplant11_column_iff`, `transplant17_column_iff`, and exact decimal failures. |
| REPORT_213, §7 neutral-symbol bounded representation | Previously paper-only | Newly covered by `Paper213.no_bounded_representation_family` and `no_bounded_two_neutral_bands`. |
| REPORT_214, §§2–4 bulk maps, fixed points, period-two classification | Same overlap cluster as REPORT_204; `PaperBulkFixedPoints` covers the arbitrary-period aligned fixed-point full iff, and `PaperTwoCell` covers actual two-cell carries, overflow collapse/invariance, and the complete nonuniform decimal temporal-cycle classification with all-time return divisibility. | PaperUniformCycles completes the uniform temporal cycles, including neutral nine. Finite-template constant-piece bounds and general arbitrary-period cyclic carry correspondence remain separate obligations. |
| REPORT_214, §§5–6 forced-overflow period-three/four examples, actual-clock restrictions, failed extensions | PaperLowCenters proves the universal at-most-three overflow restriction; PaperBulkExamples adds the9129 sharpness/first-palindrome control, the actual neutral-nine alternating-charge11 counterexample, and the exact two-step saturated-alphabet escape. | `PaperForcedOverflow` completes §5's exact saturated recurrent period-three/four classification and §6.4's necessary mod21 condition for six zero-clock phases followed by one overflow. The claimed one-step lift requires recurrent initial residues; arbitrary saturated period-four starts can require two steps. No compatible finite embedding follows. |
| REPORT_215, §§2–4 multiband transitions/residues/growth budgets | PaperMultiBand proves the arbitrary-band exact actual transition, every literal trim and length translation, full raw/trimmed charges, global spans, normalized I_j/J and unit propagation. Actual closed paths derive signed suffix congruences, exact overflow gain, the six-phase unit return condition and every unit gain divisible9. PaperSuffixBudgets supplies the exact signed optimizer; the complete ordinary bridge derives all charge/width/outer/prefix premises for the sharp period bounds. | Complete at the source necessary-condition scope: strict unit growth forces K>=18r and m>=36r; the literal prefix condition gives36r+6 for odd r. No closed interface cycle, arithmetic-optimum realization, all-time palindrome avoidance or decimal Lychrel witness is claimed. |
| REPORT_215, §5 exact finite checker and multiband safety | PaperMultiBandSafety derives the finite block-reversal palindrome test and its exact original ordinary-step equivalence. Literal trim relengthing constructs every lap from a cyclic list of actual local edges; explicit initial realization and minimal prefix reserves give all-time ordinary safety. It proves exact nonnegative/positive total-gain criteria, componentwise least initial bounds, actual band divergence, the duplicate-free state cover of size18^r*(sum(19^k))^(r+1), and every legal finite trim option. | Complete conditional checker theorem: the supplied block cap and actual cyclic edges remain hypotheses, and ordinary safety begins at step(n). No concrete accepted cycle, universal block cap or decimal Lychrel witness is asserted. |
| REPORT_215, §6 affine returns | Cyclic guards already formalized. `PaperAffineRuns` derives (32)/(34). `PaperAffineDynamics` proves the complete conserved graph classification, vanishing transient rows and constant transient coordinates from time r, matrix periodicity and finite signed guard iff (35)/(36) for any positive common cycle period, with a derived positive period and actual ordinary-return corollaries. All three algebraic controls are formalized. `PaperPermutationReturns` proves the global-permutation simple cycle-sum formula and positive/zero/negative drift classification, using exact least individual cycle lengths. | Main graph/finite guard and global-permutation cycle-drift theorems completed. `PaperLeastCyclePeriods` now derives the actual least lcm, exact eventual matrix period iff, genuine global linear permutation order, and all ordinary finite-guard specializations at that least period. Simple original-offset sums retain their global-permutation scope because transient inputs can add forcing (proved control). |
| REPORT_216, Theorem 1 palindrome criterion | `DecimalDigits.step_palindrome_iff` | Already formalized. |
| REPORT_216, Theorems 2–3 29 states/188 realizable center transitions/two closure rounds | Exact center equations and particular local cases exist. | Open: full abstraction soundness, realization of every listed edge, complete safety fixed-point calculation. |
| REPORT_216, Theorems 4–6 companion-run renewal, growth balance, palindrome counterexample | Extreme 0/18-run ancestry already exists. | Open: all companion alphabets and exact centered maximal-run statement; finite 2119 witness is a separate control. |
| REPORT_218, §§3–5 thresholds/reframing/six-phase strip counterexample | `Agent218CertificateAudit` | Already formalized at explicit registered scope. |
| REPORT_218, §2 saturated 6↔12 certificate exclusion | Existing prefix saturation and strip obstruction are supporting lemmas. | Open: common fixed-cut bridge to actual accepted certificate and final strict 2Γ<P endpoint. |
| REPORT_219, §§2–3 two-ended extension and boundary dynamics | Exterior framework and finite-history realizability exist. | Open: exact singular boundary and claimed infinite boundary trajectory statement; no finite integer follows merely from inverse limits. |
| REPORT_219, §§4–5 bounded-gap saturated-center return/finite-center endpoint system | Existing central-run ancestry and charge identities support the proof. | Open: full bounded-gap obstruction, one-digit-end case, and return congruences. |
| REPORT_219, §6 binary embedding obstructions | Overlaps REPORT_209 | Match exact coding assumptions and finite counterexamples once. |
| REPORT_220, Theorems 1–4 carry/run/refolding/nonneutral whole-word algebra | Substantial existing primitive coverage, as in REPORT_210 | Full boundary formulas and exact protected-core statements need statement-level matching. |
| REPORT_220, Theorem 5 consecutive all-even profiles | `PaperEvenProfiles.even_successor_iff_small` proves the complete iff for actual ordinary integers: under an even source profile, the successor is even iff all source coefficients are at most eight; this is also equivalent to palindromic output. | Covered, together with REPORT_207 207.3–207.4 and exact canonical/overflow semantics. |
| REPORT_220, Theorems 6–8 critical center, neutral-spacer erosion/absorption budget, exact examples | Neutral propagation and central extreme-run primitives exist. | Open: complete arbitrary-length budget and scoped obstruction. |
| REPORT_DECIMAL_FRONTIER, §1 theory | Existing various exterior scalar/prefix bounds are related. | Open: arbitrary-base exterior density 2G≤p≤bitlen(b)G, full mod-(b−1) charge law and e-word divisibility, first-column NFA filter. |
| REPORT_DECIMAL_FRONTIER, census/center/lattice/hybrid numerical findings | Explicitly COMPUTED or conditional; base-13 absorbing and base-9 lattice certificates separately formalized | Do not relabel capped searches or unverified transducer reductions as Lean theorems. |

## Cautions affecting completion accounting

* The final `RESULTS.md` sentence saying none of these reports is Lean-verified is
  stale for portions of REPORT_202/203/205/206/207/208/212/213/218. Read endpoint statements.
* A theorem that assumes the final extracted arithmetic equations does not cover
  the physical carry-to-equation bridge; Paper213 fixes exactly one such case.
* Conditional format soundness does not instantiate a decimal certificate.
* All bounded replay statements retain their finite horizon, even if uniform in
  an unbounded width or repeat parameter.
* This audit has not falsified any of the listed 20 report statements. Open entries
  remain proof obligations; their correctness is not certified by this inventory.

`PaperMultiBand` completes REPORT_215 sections2–4 and the arbitrary-band ordinary bridge formerly left open above. Its report records the signed-gain, nonunit six-phase and literal prefix qualifications.
