# Research guide

This guide describes the mathematical roles of the main research families. The exact statements remain in the Lean registries and the linked source notes. It is a guide to the current research, not a new proof or a claim that every historical paper statement has been formalized.

This fb4 candidate contains 6,661 active modules. [Accepted whole-source verification](VERIFICATION.md#current-active-verification) currently binds the 4caf universe of 6,660 modules 和 6,897 mathematical inputs. The last one-module Acceptance packet passed its own canonical gate, while final composition for 6,899 candidate inputs remains pending after workspace disconnection. Earlier 56820/cfa/df040/e891 stages retain every original success, failure 和 recovery record. Compilation does not supply a missing invariant or cap witness.

## The two questions

1. **The orbit of 196:** does repeated decimal reverse-and-add starting from 196 ever reach a palindrome?
2. **Decimal existence:** is there any positive decimal integer whose entire reverse-and-add orbit avoids palindromes?

Both remain unresolved in this repository. An accepted decimal certificate would resolve the second question. Resolving the first also needs a proof that 196, or an actual iterate of 196, belongs to the certified family. Necessary congruences do not establish that membership.

The ordinary map is `n -> n + reverse_decimal(n)`. A Lychrel claim quantifies over every future ordinary step, including the initial seed. A long finite replay, a periodic bulk row, a conditional certificate theorem, and an accepted all-time certificate are different kinds of evidence.

## How to read a claim

| Evidence | Meaning | What must still be checked |
| --- | --- | --- |
| Registered Lean theorem | An exact declaration with named modules, roots and endpoints. | Current build/replay status; the theorem's actual hypotheses; whether a proposed instance satisfies them. |
| Partially formalized source | Specific statements of a paper or report have Lean endpoints, while other statements or controls remain outside that mapping. | The source-to-endpoint coverage description. A file-name match is insufficient. |
| Paper proof | A written argument with explicit scope. | Any unproved input, computation used by the argument, and the missing Lean bridge. |
| Computed result | A completed finite run on specified input, caps and implementation. | Exact reproduction command and outcome; whether the mathematical reduction to this finite predicate is proved. |
| Conjecture or open construction | No matching proof or accepted instance is supplied. | The complete missing statement, not merely a necessary condition. |
| Failed or excluded route | A counterexample, bounded UNSAT result or scoped impossibility theorem. | Its precise family, parameter domain and boundary conditions; wider or different models may remain open. |
| Historical checkpoint | The state of a research session at a recorded time. | Later result notes and the current index supersede its task priorities. |

These distinctions apply within a single note. For example, a sound checker can be formalized while its large decimal certificate is computed only. Similarly, a paper's main theorem can be formalized while its incidental census counts remain computational.

The [reviewed source scopes](../reports/PaperProofCoverage.md#registered-source-scope-reviews) distinguish registered mixed-claim notes from notes whose stated Lean scope is already covered. The [curated annotations](catalog/coverage_annotations.json) supplement those reviews with exact remaining clauses and corrections. A missing witness for an already formalized conditional theorem is recorded as open research; it does not make that conditional theorem only partially formalized. Conversely, a named registered package does not remove a separate paper or computational claim from the [backlog](FORMALIZATION_BACKLOG.md).

## Main research families

### 1. Results directly about 196

The original prefix program proves that certain palindrome prefixes cannot occur in the orbit of 196. The established summary excludes 5,808 of the 9,000 four-digit prefixes; the complete per-prefix evidence is in [prefix4_status.csv](../calculation/prefix4_status.csv). The [legacy results catalog](../RESULTS.md) lists the prefix families and their scopes. The `Core` project in [the legacy registry](../lean/registry.json) includes `Agent113.TwoDigit.no_196_thirteen_arith`.

Other ordinary-orbit results include the absence of palindromes through time 100, unbounded digit sums with explicit escape windows, and the fact that no iterate of 196 is divisible by 3 or 9. Their project names are `Orbit196Basics`, `Agent9DigitSumWindows`, and `Agent315Orbit196Residues` in the same registry.

The [Actual196ObservationObstructions](../reports/research/Actual196ObservationObstructions/README.md) package establishes exact collisions for specified observations of actual iterates. At time 105, width, both outer eleven-digit blocks, modulo 99 和 exact digit sum also fit a different palindrome. At time 602, those observations fit a different nonpalindrome whose next step is palindromic, while the actual next step is not. At time 10, even the specified full/parity-separated histograms, folded-pair histograms, centre 和 boundary data fit a comparison seed that reaches a palindrome after 19 steps. These rule out the stated classifiers that must be sound for every integer, or globally closed safety invariants using those observations. They neither place the comparison integers on 196's orbit nor exclude every possible invariant. The separate 39-cell seed-prefix theorem retains bounded-coefficient hypotheses; it does not establish actual-196 entry.

[Actual196FoldedDFAMinimumStates](../reports/research/Actual196FoldedDFAMinimumStates/README.md) is a different limitation on invariant design. Any original full folded-word DFA accepting seed `([7], some 18)`, closed under the actual update on every admissible accepted word, 和 safe against both original bad-word patterns has at least 20 total states. A rejecting sink counts. Its reusable finite-prefix certificate checks 20 prefixes 和 all 190 common-suffix distinctions, supported by the literal positive/negative chains. The old eleven-state bound is only a corollary. No accepting DFA or minimum attainable state count is constructed. The separate candidate-110 palindrome chain is not an asserted actual196 orbit segment.

[Actual196BooleanCertificate](../reports/research/Actual196BooleanCertificate/README.md) adds a direct conditional route to the original `Decimal196Conjecture`. A Boolean DFA passing the one-hot, finite safety-row, Horn-closure 和 exact seed checks suffices. Monitor correspondence handles the original full-word bad patterns, including one-digit 和 optional-center boundaries. The seed `([7], some 18)` represents 887, the first ordinary step from 196; the proof handles the initial value separately. No satisfying certificate is supplied. The Boolean 20-state wrappers reuse the previous generic theorem. The exact candidate 110 accepts the seed but fails closure at an explicit admissible accepted word; it is not an actual-orbit counterexample. Nine extra saved transitions through time 19 extend only a finite positive prefix.

**Role:** the prefix 和 observation results restrict the actual orbit or the stated invariant formats. The Boolean checker gives an all-time implication about 196 under a still-missing accepted certificate. No supplied instance establishes the conclusion. The cyclic backward abstractions for fourteen three-digit prefixes explain a limit of that particular prefix method; an abstract cycle is not a realized palindrome hit.

### 2. Sound certificate formats

Several reusable Lean frameworks convert a fully accepted cycle of whole templates into an ordinary all-time orbit. The original `CertificateToLychrel` project gives `Agent112.Admissibility.certificate_existence_of_check`; neutral, absorbing and lattice formats add explicit bands and centres. The later [multi-counter framework](../lean/registry.d/MultiCounterJunction.json) permits multiple counters and intermediate resource transfers. The [moving-wall framework](../lean/registry.d/MovingWall.json) tracks changing junctions and both sides of the physical carry system.

Positive controls establish Lychrel families in other bases. In particular, the [base-6 Hughes check](../results/Base6HughesNeutralCycle.md) was added after the old README's list of bases. Its [registry](../lean/registry.d/Base6HughesNeutralCycle.json) attributes the family to T. B. Hughes and treats the repository's independent check as a control. Other-base instances do not transfer automatically to base 10.

The following table identifies the actual existence statements. It counts bases and families, not each alternate certificate or proof of the same existence result. It makes no priority claim about discovery outside this repository.

| Base or family | Exact registered existence endpoint | Canonical source and scope |
| --- | --- | --- |
| Every `2^ell`, `ell >= 1` | `PaperRegularFamily.exists_lychrel_power_two` | [PaperRegularFamily](../lean/registry.d/PaperRegularFamily.json): ordinary all-time family for every power of two; subsumes existence at 2, 4, 8, 16, 32 and larger powers. The older individual calibration certificates remain historical supporting proofs. |
| 6 | `Base6Hughes.exists_lychrel6` | [Base6HughesNeutralCycle](../lean/registry.d/Base6HughesNeutralCycle.json): twelve-edge checked instance of the attributed Hughes family. The associated search timings are separate computations. |
| 9 | `LatticeBand.Base9.exists_lychrel9` | [LatticeBand](../lean/registry.d/LatticeBand.json): explicit ten-edge periodic absorbing-band certificate. A second certificate and the moving-wall/multi-counter controls prove the same existence conclusion. |
| 11, 17, 26 | `Agent213.KnownBases.exists_lychrel11`, `Agent213.KnownBases.exists_lychrel17`, `Agent213.KnownBases.exists_lychrel26` | [Agent213KnownBaseMechanisms](RESEARCH_INDEX.md#agent213knownbasemechanisms): checked neutral-band families. [PaperSealFamilies](../lean/registry.d/PaperSealFamilies.json) separately formalizes the literal printed source families, including zero-run cases. |
| 13 | `AbsorbingBand.Base13.exists_lychrel13` | [AbsorbingBand](RESEARCH_INDEX.md#absorbingband): explicit ten-edge absorbing-band certificate. Its alternate certificate and moving-wall/multi-counter controls are not additional bases. |
| 20 | `Agent116.Base20.exists_lychrel20` | [Agent116Base20Certificate](../lean/registry.d/Agent116Base20Certificate.json): recovered checked eight-edge neutral-band certificate and explicit 216-digit seed. The omitted historical seed in REPORT_203 is not identified with this reconstructed seed. |

No registered endpoint in this table asserts base-10 existence. Conditional decimal endpoints such as `N228Construction.lychrel_from_first228` belong to the outstanding-construction table, not the list of supplied witnesses.

**Role:** the implication from an accepted certificate to an all-time witness is available. The missing positive result is an actual accepted decimal instance, together with the exact canonical seed, all physical edges, nonpalindrome guards and nondepleting counter growth.

### 3. Neutral-wire and fixed-template obstructions

The neutral-band census produced decimal period-11 and period-12 exterior streams. The [all-period neutral-cap result](../results/NeutralBandNoCapAllPeriods.md) describes a computed all-width reduction. The later [moving-wall result](../results/MovingWallFormatAndWireNoGo.md) supplies Lean-checked all-time no-go certificates for the specific p11 and three p12 9-wires. The [multi-counter report](../reports/MultiCounterJunction.md) distinguishes its formal soundness theorem and small checked control from its larger computed certificates.

The old fixed T* target in [FOCUS_SWARM](FOCUS_SWARM.md) is superseded by [T12NoTemplateReturn](../results/T12NoTemplateReturn.md). That paper-plus-computation result excludes the stated fixed-q T12 returns over `120m` steps with `k >= 90m+10`. It explicitly leaves different overflow rates, cross-q cycles, other template shapes and smaller single-return regimes outside its scope. Its complete claim is not a Lean theorem merely because related root or pumping lemmas exist.

**Role:** these exclusions prevent repeated searches of already decided families. They are not a global proof that decimal Lychrel numbers do not exist.

### 4. Period-8 lattices, centres and exterior searches

The rec0/rec1/rec2 lattice program studies the physical centre or moving seam needed to join a periodic exterior to its mirror. Root reachability, a periodic bulk, a centre, and a complete cycle are separate obligations. The [November status report](../reports/DecimalStatus20261110.md) records fixed-period and bounded-depth exclusions, including which SCC classes remained budget-limited. Its date is part of its scope.

The old E1 task has substantial later coverage: [OpenProblemsSync20261223](../reports/OpenProblemsSync20261223.md) points to the key-free period-at-most-32 exterior census and the proof excluding the 560 streams omitted by the original 127-bit key. Its three-word open list is itself superseded by [UniformBandOpenCellsStatus](../results/UniformBandOpenCellsStatus.md): among the 54 capped period-at-most-32 census words, only `(01)^16` remains open for the specified 9-wire/uniform-band question. The other closures retain their stated premise (B); this does not decide every nonuniform-band or higher-period question. A capped or timed-out stream must remain undecided.

The rec0 reference-return program has two proved finite shields. [P8SharpShield](../lean/registry.d/P8SharpShield.json) proves the T160/q8 shield and its conditional q8-to-q10 complete return. [P8SharpShield240](../reports/P8SharpShield240.md) proves protection through 240 steps for every bounded finite centre and every reserve q>=11, including empty or nonsymmetric centres. It reuses the first 160 steps and verifies80 new two-inlet edges. For the same bounded centre, the complete q11-to-q14 raw target is equivalent to q240-to-q243; for bounded symmetric centres, the ordinary numerical q11 endpoint is equivalent too. Reserve11 is sufficient without a global minimality claim. Neither shield supplies a returning centre.

For general complete rec0 returns, conservative reserve (`T ≤ q`), an actual universal `RawShield`, or one complete per-seed `TraceShield` yields `T = 80 * e`. The per-seed trace requires a phase-correct protected factorization at every actual time `n ≤ T`, then supports lifting to every larger reserve and conditional ordinary all-time safety. The universal T240 shield discharges this protection obligation in its stated domain. Outside that domain, terminal protection alone does not establish the full trace. Positive-time literal returns themselves force centre boundedness and symmetry.

The [ten-module Reachability registry](../lean/registry.d/P8ReturnReachability.json) records 68 endpoints. Its [executable checker](../lean/P196/P8ReturnReachability/Check.lean) checks every actual row, including both endpoints, and the exact numerical closure. `checkB_iff` proves acceptance exactly for positive time, positive target reserve, bounded symmetric centre, complete actual TraceShield and literal return. Soundness gives the clock and a positive ordinary Lychrel seed; completeness does not assert that a terminal return automatically provides intermediate protection. There is no accepted concrete checker input. The separate [13-module Shield240 registry](../lean/registry.d/P8SharpShield240.json) records 11 endpoints; its finite universal protection and conditional return implications are formalized.

The [charge law](../lean/P196/P8ReturnReachability/Charge.lean) adds a necessary odd-centre condition: every actual complete rec0 return with T>=6 and odd C.length has `alternatingSum C % 11 = 4`. It assumes no shield or centre symmetry and derives any required coefficient bound from positive-time return. This restriction does not apply to even centres. Existing six-step ordinary divisibility and folded-word algebra are reused.

[P8ReturnReachability](../reports/P8ReturnReachability.md) still separates every complete T160 returned seed from every iterate of 196 at independent times. A protected complete return whose orbit actually intersects 196 must have240 dividing T and3 dividing e; satisfying that arithmetic restriction does not construct an intersection. The [explicit Reentry counterexample](../lean/P196/P8ReturnReachability/Reentry.lean) refutes only backward invariance of the protected class, not complete returned cycles.

**Role:** finite protection, executable-checker soundness/completeness, exact target reductions and necessary charge laws are proved. A centre satisfying the complete return remains the open construction. A decimal witness would still need a separate orbit connection to resolve 196 specifically.

### 5. X07 exact renewals

The [eleven-addition X07 theorem](../lean/registry.d/PaperX07Renewal.json) constructs guarded exponent doubling for every even width at least 42, with exact ordinary additions and nonpalindromicity through both endpoints. The separate short-return, rigidity, divisor and predecessor packages formalize distinct statements; their source coverage is recorded in [PaperProofRecentAudit](../reports/PaperProofRecentAudit.md) and the individual `PaperX07*` proof maps.

The [predecessor package](../lean/registry.d/PaperX07Predecessors.json) proves that the specified known returns cannot immediately restart either known mechanism at their next guarded exit. This closes a particular proposed repetition, not every possible indirect composition.

The short-return families do not all have the same formalization status:

| Source family or obligation | Current exact coverage | Still separate |
| --- | --- | --- |
| Three-addition return | `PaperX07ShortReturns.guarded_three_addition_return` gives examples for every `h >= 3`; [PaperX07Rigidity](../lean/registry.d/PaperX07Rigidity.json) proves minimality and the universal three-addition endpoint classification. | A repeatable composition after the next guard exit. [PaperX07NextExit](../lean/registry.d/PaperX07NextExit.json) proves the exact next-exit chain and excludes consecutive three-addition returns there. |
| The two four-addition source families | [AgentX07FourStepBridges](../results/AgentX07FourStepBridges.md) contains paper proofs and finite controls. The [coverage audit](../reports/PaperProofCoverage.md) records the missing all-parameter ordinary/carry formalization. | Both exact four-addition source theorems and their intermediate safety need their own confirmed Lean mapping; the three- and eleven-addition packages do not establish them. |
| Explicit five-addition return and gauge | `X07FiveReturn.return_all_h_nonpal` and `X07FiveReturnGauge.return_all_h_nonpal` formalize the explicit families; the gauge [registry](../lean/registry.d/X07FiveReturnGauge.json) also identifies the guarded source and exact ordinary-orbit equality. | [X07GaugeReturnClosure](../results/X07GaugeReturnClosure.md) makes stronger arbitrary-gauge and full known-family compatibility-graph paper claims; an explicit gauge example does not formalize that entire graph. |
| Eleven-addition doubling | `PaperX07Renewal.guarded_eleven_addition_doubling` covers every even exponent at least 42. `PaperX07PalindromicSources.guarded_palindromic_doubling` covers every nonempty palindromic count list and extends the result to bounded realizations of the same signed differences. | An indefinite guard-restoring composition. [PaperX07Predecessors](../lean/registry.d/PaperX07Predecessors.json) and [PaperX07PalindromicSources](../lean/registry.d/PaperX07PalindromicSources.json) give the scoped predecessor and next-exit nonrestart statements. |

Historical package notes that list minimality, next-exit analysis or permutation guard formulas as outside that particular package must be read with their companion links. A package boundary is not evidence that the statement remains unformalized everywhere in the repository.

**Role:** one renewal is fully constructive and parameter-uniform. A genuinely repeatable, physically guarded composition with nondepleting resources is still required for an all-time decimal witness.

### 6. N76, N152 and N228 moving-wall assemblies

The [N76 bridge](../lean/registry.d/N76CycleLift.json) derives all 456 original edge checks from the first 76 accepted checks. The [N152 bridge](../lean/registry.d/N152CycleLift.json) does so from a genuinely 152-indexed seam family without identifying different lap words. Both reuse the complete cycle ledger, minimum counters `(2,2)` and gains `(3,18)`.

The [N228 bridge](../lean/registry.d/N228CycleLift.json) retains three independently indexed 76-phase laps, including the actual last-to-first seam. Its accepted first-228 premise yields the ordinary 456-step growing return and conditional Lychrel seeds. The general accepted root residues are `m, 7m, 4m` modulo 9. The selected root-mass-2 branch follows `2 -> 5 -> 8 -> 2`; [whole-lap normalization](../lean/registry.d/N228LapRotation.json) makes that representative sufficient within the accepted width-18 class-2-modulo-3 branch. The [modulo-11 rows](../lean/registry.d/N228Mod11Rows.json) retain their own width and prefix hypotheses. These results supply constraints or a scoped normalization, not an accepted seam or ordinary-orbit identity.

[N228OddCellJoin](../reports/N228OddCellJoin.md) preserves the exact 76 eight-field tuples, both decimal-normalization relations 和 their shared digit-sum variables. [N228OddRowSupportOriginal](../reports/N228OddRowSupportOriginal.md) keeps both physical carry bits 和 every actual cell field when embedding a supplied valid strip in a supported path. Explicit masks, boundary memberships 和 shared-variable consistency remain hypotheses. These are attributed dependency intakes; neither supplies a seam, validates a solver state or proves serialization correspondence.

The [N152 reachability theorem](../results/N152SeedReachability.md) proves that every accepted N152 seed orbit is disjoint from every iterate of 196: the former is divisible by 3, the latter never is. Thus a future N152 witness could establish decimal existence while still having no bearing on the 196 orbit. The N228 congruence-compatible seed selection removes that particular elementary obstruction but supplies no reachability proof.

**Role:** accepted-seam-to-ordinary-orbit soundness is formalized. The outstanding positive task is to construct and check one complete accepted seam family. No accepted N228 family, decimal witness or decision of 196 is present in these bridge results.

The [width-at-most-17 N76 exclusion](../results/N76SeamChainWidth17.md) is a bounded computation using uncertified UNSAT answers. Its hand port and solver encoder are not a complete Lean certificate. Widths at least 18 remain undecided by that result; its bounds cannot be transferred to N152, N228 or T72. [N76TenEdgeChain](../reports/N76TenEdgeChain.md) and [N76TerminalFourChain](../reports/N76TerminalFourChain.md) prove specified connected local blocks, with their missing entry/next-edge/closure obligations retained. Neither block is an all-time return.

#### Uniform finite caps

[UniformCapGluing](../results/UniformCapGluing.md) supplies the finite certificate interface: two compatible lists of exactly 228 physical cap rows at one common rotation of the published six-cycle, including the real 227-to-0 closure. Accepted `capsB` in `SixChecker.lean` gives original `First228`. The existing assembly then yields ordinary all-time safety with both exterior counters at least 2 和 uniform middle length `n+4`. An actual accepted cap pair is still missing.

[Converse](../results/UniformCapConverse.md) recovers cap acceptance from the original seam only with aligned left cuts, bounded scalar data, both binary reset carries 和 the stated digit/successor equations. For a fixed compatible stream, feasibility is unchanged across uniform middle lengths at least 4. [Symmetry](../results/UniformCapSymmetry.md) reduces the paired six rotations to two parity cases; separately accepted caps align when their rotation parities agree. Neither result constructs a cap.

[Accounting](../results/UniformCapAccounting.md) keeps every physical guard 和 all 228 independent rows. [AutomaticWidth](../results/UniformCapAutomaticWidth.md) derives constant cap width from actual edge acceptance, so the associated charge wrappers no longer need an extra width premise. The [left-tail](../results/UniformCapLeftTail.md), [right-head relation](../results/UniformCapRightHeadRelation.md), [advance](../results/UniformCapRightHeadAdvance.md), [pinning](../results/UniformCapRightHeadPin.md) 和 [width-17](../results/Left17CapSearch.md) results are necessary conditions. [UniformZeroCap](../results/UniformZeroCap.md) excludes every finite returning right cap against constant zero bulk; its original-seam consequence retains aligned left cuts. Nonzero 和 nonuniform middles remain separate.

The attributed [N76 literal bridge](../results/N76LiteralBridge.md) 和 [N152 carry separation](../results/N152CarrySeparation.md) supply checked dependencies, not additional accepted all-time instances. [Arbitrary-width charge](../results/N76ArbitraryWidthCharge.md) keeps all 228 independent rows; [mass encoding](../results/N228MassEncoding.md) keeps the shared arbitrary root. The [width-64 charge encoding](../results/N76ChargeBinaryEncoding.md) 和 [local Boolean circuit laws](../results/BooleanCapCircuit.md) certify their stated arithmetic interfaces, not a complete external SAT encoder or solver result. [Spatial four-bulk](../results/N228SpatialFourBulk.md) supplies exact local periodic bulk/cut equations without finite cap attachment.

#### Periodic caps 和 necessary left-tail constraints

The [spatial-cap intake map](../research/checkpoints/f86-spatial-bulk-20261224/README.md#current-formal-correspondence) links each exact package to its active source. Generic [PeriodicCapGluing](../lean/registry.d/PeriodicCapGluing.json) keeps actual directional exits, distinct boundary digits, physical guards 和 aligned cuts in nonconstant cap separation. [PeriodicResetTiles](../lean/registry.d/PeriodicResetTiles.json) supplies conditional ordinary assembly from bounded reset tiles, an exact 228-periodic word stream 和 accepted complete caps; both ordinary exterior counters remain at least 2.

The [Right114 extension](../results/UniformCapGluing.md#exact-shorter-right-cycle-interface) uses the actual RIGHT frame's period 38 to lift a complete 114-edge right cycle, including its closing edge, to 228. All 228 LEFT obligations remain. This is a sufficient shorter-right interface, not a proof that every returning cap has that shorter presentation.

[Spatial-three](../results/N228SpatialThreeBulk.md) proves that **no finite right cap returns in exactly 228 steps**, at any spatial cut, including width zero. The physical mass recurrence changes residue by 3 modulo 9 over the purported cycle. The same package's left-side theorem only rules out twice repeating a 114-step block. Other bulk families 和 longer periods remain outside this conclusion.

[Spatial-eight](../results/N228SpatialEightBProgress.md) has a different status. Its right cut-1 root charge is 2 at even width 和 6 at odd width; the left cut-5 charge is 3/1. A time shift of 114 also moves the spatial cut by 4, without identifying the independent temporal halves. General right-cap exclusion still requires both short-cap exclusion below width 8 和 forced bulk heads on every wider returning cap.

Actual uniform-left extraction retains the real third predecessor 和 inward prefix carry. Returning-cap root domains apply separately at roots 0, 76 和 152. [RootThird](../results/UniformLeftRootThird.md) further restricts rotation 1 at phase 0 to third coefficient 0–5 or 9–14. Its [MiddleLap extension](../research/checkpoints/f86-middle-lap-20261224/README.md) restricts rotation 0 at the independent phase-76 root to 4–9 or 13–18. Both require root width at least 3; the latter uses actual 76-to-77-to-78-to-79 edges 和 inward prefix carries, without equating the lap-root words. The saved 139-of-258 rotation-1 READY observation 和 the separate 65-state/195-occurrence rotation-0 control are computations, not Lean correspondences for an external frontier. The relaxed 228-tail countermodel only refutes uniformity of the relaxed local relation: its freely chosen per-edge predecessors/carries need not come from one physical prefix. The now-active [FrontFailure](../lean/registry.d/UniformCapDefect.json) retains its separate front-retreat/gauge-collision scope.

### 7. General arithmetic and paper-proof conversion

The `Paper*` packages cover actual carry laws, root automata, run rewrites, centre flux, finite template graphs, counter budgets, symmetry, moduli and several complete classifications. They must be indexed by statement and model, not merely by an agent name. For example, the open-path root-factor theorem uses coefficients 0 through 18, whereas the older F1 language uses closed walks on positive coefficients; matching the automaton's title does not identify these theorems.

The existing [source inventory](../reports/PaperProofCoverage.md), [legacy audit](../reports/PaperProofLegacyAudit.md), [recent audit](../reports/PaperProofRecentAudit.md), and [automaton-family audit](../reports/PaperProofAutomatonAudit.md) already contain valuable semantic mappings. They distinguish complete mathematical conversion, partial supporting lemmas and unformalized numerical controls. Their original baseline counts are historical counts, not current repository totals.

**Role:** these results supply constraints and reusable proof machinery. A local identity does not become a decimal existence theorem without the physical realization and repeated-return argument required by the chosen format.

### 8. W20/V3 exact numerical and raw return

[V3JunctionClosure](../lean/registry.d/V3JunctionClosure.json) proves the original 72-edge cycle criterion. [V3FiniteReturnBridge](../lean/registry.d/V3FiniteReturnBridge.json) closes the finite-return-to-splice implication for the fixed rec0/W20 exterior, `V=[10,10,4]`, `C=[10,10]`, and a length-24 junction with natural coefficients at most 18. Its original premise is equality of the complete raw word after 72 steps: outer count 8 remains fixed, inner count 32 becomes 38, and the same J24 returns.

[V3NumericalReturn](../results/V3NumericalReturn.md) now proves that the exact ordinary numerical endpoint equality `orbit 10 (val 10 (sourceWord J)) 72 = val 10 (targetWord J)` is equivalent to that literal return for every J in this precise family. The reused `V3FiniteReturnBridge.orbit_lengths` derives endpoint length 676 from the length-640 source. Both complete endpoint words are symmetric and bounded by 18, so established fixed-width symmetric valuation injectivity applies without extra length or symmetry assumptions on the junction.

The original bridge derives every intermediate factorization, local splice and closing junction. The new `numeric_return_cycle` and `numeric_return_lychrel` endpoints reuse that assembly to obtain original cycle acceptance and a positive ordinary decimal Lychrel seed from the exact numerical equality. The original all-counter theorem also remains available after conversion to the raw premise. Exact source scopes are in [V3FiniteReturnBridge/Bridge.lean](../lean/P196/V3FiniteReturnBridge/Bridge.lean) and [V3NumericalReturn/Bridge.lean](../lean/P196/V3NumericalReturn/Bridge.lean).

**Role:** the numerical/raw reformulation and finite-return-to-all-time implication are formalized. A concrete returning J24 and a formal SAT encoder equivalence remain outstanding. The conditional theorem supplies no accepted witness or connection to the actual orbit of 196; constructing the junction is open mathematics, rather than a missing proof of the registered implication.

### 9. W20/scalar T240 cap constraints

[W20ScalarT240](../reports/W20ScalarT240.md) treats the moving W20/scalar-start-8 mask-1000 family. Its seven modules 和 current 29 endpoint entries reuse the original checker 和 scalar-tail proof. Actual normalization carries give two-column equations; three coupled edges remove the 25/26/27 defect in each lap. Heads are bulk outside 45/125/205, where `{4,9}` remains necessary. Only known lattice ports repeat 80; all 240 unknown rows 和 actual scalar-side inlets remain independently indexed, including 239-to-0.

The exact [Construction](../lean/P196/W20ScalarT240/Spec.lean) asks for width >= 23 和 all 240 physical edges. [InnerColumns](../reports/W20ScalarT240InnerColumns.md) supplies actual penultimate-column domains 和 reset. [PairedDomains](../reports/W20ScalarT240PairedDomains.md) proves the necessary lower bound 3 和 142 phase-labelled possible column pairs; reset implications apply only at 5/6/10. The 12-phase pair clock does not identify unknown cap rows. Earlier Python/V8 controls 和 the two-column census retain their external program/data obligations.

[FourthPhysical](../reports/W20ScalarT240FourthPhysical.md) derives the actual fourth-from-scalar-tail relation at width at least 4, retaining the real inward carry, both normalization exits, the stationary predecessor data 和 all 240 independent rows. [FourthDomains](../reports/W20ScalarT240FourthDomains.md) now completes the finite follow-through: initial membership, eight exact incoming/outgoing pruning rounds, projected/removed tables 和 the actual `FourthGraph` consumer. Final count theorems give 561 phase-labelled triples, 130 projected phase pairs 和 twelve removals. The three-array export matches the active literals 和 saved JSON. The raw [historical consumer](../research/checkpoints/4363-t240-fourth/README.md) has the same four public statements with one differing proof line; its original variant is preserved, not asserted to compile. External edge counts, software controls 和 generator equivalence remain separate. Arithmetic phase 12 does not identify cap rows or supply a cap witness.

[FifthPhysical](../reports/W20ScalarT240FifthPhysical.md) extends the necessary actual suffix relation to width at least 5. The same stationary predecessor 和 actual omitted-prefix carry project to the fourth relation, preserving both exits, the true width-5 W20 boundary 和 all 240 original edges. The separate 12-round graph pruning to 2,067 states/3,642 edges is computed. [FifthSupport](../reports/W20ScalarT240FifthSupport.md) completes the generic bidirectional rank argument, necessary successor membership 和 two 19-slot probes. The generic theorem requires an actual path with `next (prev t) = t` 和 the two directional rank inequalities; it assumes no finite period. Packed rank zero alone does not imply seed membership. A full 240-row consumer must establish positive entries at both ends, all finite checks, true closing-edge indices 和 a literal surviving-projection fact. The missing full Fifth certificate, external graph/Lean equivalence 和 actual 240-edge Fifth consumer remain separate; the Fourth finite-domain prerequisite is complete. No cut is activated.

Six [OuterTriple](../reports/W20OuterTriple.md) endpoints certify eight specific weaker 240-row traces 和 interface controls. Two 80-row blocks compress these witnesses without imposing a period on unknown physical rows. Full low exits, scalar boundaries 和 deeper temporal sharing are omitted. The phase-45 collision, failed width-4 completion 和 inward-port mismatches remain valid controls.

[ExceptionalPrefix](../reports/W20ExceptionalPrefix.md) preserves the valid isolated 48-to-53 partial chain 和 excludes its specified saved phase-47 predecessor. This finite control is distinct from a generic physical projection.

[PrefixPhysical](../reports/W20PrefixPhysical.md) now derives `partialEdgeB` from every permitted positive actual prefix, with the carry computed from its omitted reversed suffix. [SavedPrefixCap](../reports/W20SavedPrefixCap.md) binds the seven shared triples at 47..53 和 excludes exactly the eight saved representatives at width >= 5. This does not exclude every path sharing their head masks, smaller widths or all caps. The generic necessity mapping to the particular OuterTriple `tripleEdgeB`/`traceB` checker remains a distinct statement; the old weaker certificates remain valid.

[ScalarGauge](../reports/W20ScalarGauge.md) gives explicit width `W` to `W+1` transports in both directions, without same-width inverses. [ScalarSuffix](../reports/W20ScalarT240ScalarSuffix.md) gives padding 和 conditional removal, retaining actual matching low exits at every phase. Its least-width defect consequence still assumes an accepted cap exists.

[Mass](../reports/W20ScalarT240Mass.md) binds the existing conservation law to actual rows. [W20Charge](../reports/W20Charge.md) binds modulo-11 charge to the complete physical checker. Its 480 phase/parity values give root residue 9 at even width 和 6 at odd width. [PhaseMass](../reports/W20ScalarT240PhaseMass.md) follows one actual root residue modulo 9 through `n <= 240`. The 2,649 runtime integers comprise 240 debits, 240 credits 和 nine 241-entry tracks. Their diagnostic closure is not an additional kernel theorem. Original failed diagnostic-containing source 和 corrected canonical intake remain distinct historical stages.

[ChargeQuotient](../reports/W20ScalarT240ChargeQuotient.md) is a width-23 consumer of the existing phase-charge table. Actual even/odd-position sums satisfy `E <= 216`/`O <= 198`; their modulo-11 condition is equivalent to `E + 198 = O + 11*k + q(t)`, `k < 38`. The phase residue `q(t)` is unrelated to the exterior reserve parameter. This completed arithmetic reformulation does not prove Python/SAT encoder correctness, activate an adder constraint, change the stopped query or construct a cap.

[ChargeSupport](../reports/W20ChargeSupport.md) 和 [JointChargeSupport](../reports/W20JointChargeSupport.md) bind actual carry 和 ordered source charge. [Row239Certificate](../reports/W20Row239Certificate.md) supplies 10 direct cuts; [Downstream](../reports/W20Row239Downstream.md) supplies the other 7. All 17 are formal conditional consequences of `capsB 23` 和 exact frozen `DomainsFit`. Indices are zero-based. Current producer/cursor compatibility, external serialization/JavaScript correspondence 和 clock-one 440 support remain separate. A certificate whose mask premise is unestablished cannot become an automatic producer cut.

[PairedEndSupport](../reports/W20PairedEndSupport.md) adds complete source-prefix/suffix conditioning to the established clock-zero joint support. The same actual pair works for every column 和 field, with the original masks, source charge, boundary memberships 和 actual block-table memberships retained. Pinning only the source coefficient field preserves its identity across physical 和 charge transitions. Empty 和 overlapping blocks are allowed within the width bound. The generic theorem does not import pending outer/inner finite tables; the saved 24,884-pair cost is list-size arithmetic, not a new support census or measured pruning result.

[W20Assembly](../reports/W20Assembly.md) completes the full accepted-cap bridge. Original `capsB` supplies centre `Q0 ++ [8,8] ++ Q0.reverse` 和 a literal 240-step raw return with exterior gain 3 for every `q >= 1`. The exact core enlargement is 243 tiles per side. Its actual within-block trace gives ordinary all-time nonpalindromicity already at reserve 1, without asserting reserve 0 impossible. [ScalarPairing](../reports/W20ScalarPairing.md) specializes existing `pairs_frame` list identities; the five modules/two groups have 43 registered endpoints. They retain both exits, actual overflow, positive scalar stock `[2,1,1,2]` 和 genuine 239-to-0 closure.

[W20ScalarT240Acceptance](../reports/W20ScalarT240Acceptance.md) is the acceptance composition interface for the same physical predicate. Exact 240-row length plus twelve blocks of twenty original edge checks imply `capsB width rows = true`; the last check remains 239-to-0. The three endpoints add no candidate, relaxed physical check or separate width threshold. They allow bounded checking of a future concrete cap before reusing the established assembly theorem; that missing accepted instance remains open research.

The 1,920 saved single-edge controls 和 independent Python audit remain separate computational evidence. Their [replay helper](../research/checkpoints/494839-w20-assembly/README.md#reproduce-only-the-saved-audit) decodes preserved inputs 和 retargets only an isolated copy of the historical script. It does not generate new samples or claim a complete cycle.

The [historical checkpoints](../research/checkpoints/) preserve computed, uncompiled 和 failed stages with current proof links. The conditional full-cap-to-ordinary-orbit implication is complete. An accepted full cap remains missing; no unconditional decimal Lychrel witness or 196 decision follows.

### 10. Completeness of supported finite relations

[LayeredDomainCompleteness](../results/LayeredDomainCompleteness.md) proves two reusable statements about a supplied finite-horizon layered relation. Singleton endpoint conditions 和 predecessor/successor support place every specified retained value, or retained adjacent edge, on a complete path from the common root back to itself. The value theorem includes horizon 0; the edge theorem includes the final edge. The value type 和 domains need not be finite. These are completed generic proofs, not a certificate that particular computed scalar domains match physical caps or ordinary decimal dynamics.

[N228OddRowSupportPaths](../reports/N228OddRowSupportPaths.md) has a different input contract: it characterizes an executable finite-list forward/backward algorithm by complete prefix/suffix paths through the same selected row. The row/state types are arbitrary, with finite candidate lists 和 decidable state equality. The abstract LayeredDomainCompleteness theorem above starts from support hypotheses rather than proving that algorithm correct. Applications must still supply physical boundaries 和 permitted rows.

[EvenPeriodAffineReset](../reports/EvenPeriodAffineReset.md) reuses a generic scalar-reset theorem for a positive even period, comparing an actual residue with a supplied cyclic affine solution. Even source slopes are zero; odd slopes retain their stated freedom. This dependency intake does not imply that unknown cap rows share the affine clock's period or that a physical cap exists.

## Canonical records for overlapping claims

The source presentations remain as provenance. Shared statements should be cited through these existing packages; repeated reports are not independent discoveries. The canonical overlap groups, including distinct N76/N152/N228 hypotheses, the V3 bridge reuse and the rec0 shield/return interfaces, are maintained in [coverage_annotations.json](catalog/coverage_annotations.json) and included in the catalog metadata.

| Overlapping presentations | Canonical shared records | Boundary to preserve |
| --- | --- | --- |
| REPORT_204 / REPORT_214 aligned fixed points and period-two bulk | [PaperBulkFixedPoints](../lean/registry.d/PaperBulkFixedPoints.json), [PaperTwoCell](../lean/registry.d/PaperTwoCell.json), [PaperUniformCycles](../lean/registry.d/PaperUniformCycles.json), [PaperPeriodicCarry](../lean/registry.d/PaperPeriodicCarry.json) | Fixed points, temporal cycles and finite-word embedding are different claims. |
| REPORT_205 / REPORT_215 affine returns | [PaperAffineRuns](../lean/registry.d/PaperAffineRuns.json), [PaperAffineDynamics](../lean/registry.d/PaperAffineDynamics.json), [PaperPermutationReturns](../lean/registry.d/PaperPermutationReturns.json), [PaperLeastCyclePeriods](../lean/registry.d/PaperLeastCyclePeriods.json) | The simple cycle-sum formula requires a global permutation; transient coordinates can contribute forcing. |
| REPORT_205 / REPORT_215 multiband budgets | [PaperMultiBand](../lean/registry.d/PaperMultiBand.json), [PaperAdjacentModuli](../lean/registry.d/PaperAdjacentModuli.json), [PaperSuffixBudgets](../lean/registry.d/PaperSuffixBudgets.json) | Necessary arithmetic optima are not necessarily attained by an accepted physical cycle. |
| REPORT_202 / REPORT_203 / REPORT_212 regular family | [PaperRegularFamily](../lean/registry.d/PaperRegularFamily.json) and the shared [bulk arithmetic](../lean/registry.d/PaperBulkArithmetic.json) | REPORT_212's specific fixed-time nonreturn is separately [PaperRegularNoReturn](../lean/registry.d/PaperRegularNoReturn.json). |
| REPORT_207 / REPORT_220 consecutive even profiles | [PaperEvenProfiles](../lean/registry.d/PaperEvenProfiles.json) | The neighboring low-center, run and spacer-budget theorems remain distinct. |
| REPORT_209 / REPORT_219 binary block-code obstruction | One [open legacy claim cluster](../reports/PaperProofLegacyAudit.md) | No complete Lean mapping is established; duplicating the paper presentation does not close it. |
| Y13 first-exit and X07 renewal reports | [PaperX07ShortReturns](../lean/registry.d/PaperX07ShortReturns.json), [PaperX07Rigidity](../lean/registry.d/PaperX07Rigidity.json), [PaperX07SecondDivisors](../lean/registry.d/PaperX07SecondDivisors.json), [PaperX07NextExit](../lean/registry.d/PaperX07NextExit.json) | Use repaired actual-exit hypotheses. The old broad interval claim is refuted. |
| Agent12 root/three/four/five/six-column reports | [PaperAdjacentCounts](../lean/registry.d/PaperAdjacentCounts.json), [PaperAdjacentOnes](../lean/registry.d/PaperAdjacentOnes.json), [PaperAdjacentTransferCounts](../lean/registry.d/PaperAdjacentTransferCounts.json) | Share history semantics; retain the distinct exact count/exclusion endpoints and separate numerical census totals. |


## Reading failed work and computational outcomes

The [renewal synthesis](../reports/RenewalSynthesis20261221.md) and [continuation](../reports/RenewalContinuation20261221.md) reports preserve exact models, finite results, positive controls and unresolved solver outcomes. An UNSAT claim is limited to its input predicate and reference widths; UNKNOWN, a time limit or process exit 137 establishes no nonexistence theorem. Re-running identical predicates is not new mathematical coverage.

The [GPU computation preprint](../calculation/paper/preprint/p196_computation.tex), its compiled PDF and two figure PDFs describe finite production/replay evidence. The preprint explicitly claims no formal verification. Its pair-sum arithmetic, bit-sliced carries, certified intervals and replay implementation still need exact implementation-to-mathematics correspondence; measured checkpoints establish no all-time conclusion. All four artifacts are accounted for, with the TeX source represented in the same [central backlog](FORMALIZATION_BACKLOG.md) as Markdown research.

The [U32 recovery record](../calculation/new_structures/U32/RECOVERY.md) distinguishes the restored finite row-map/48-phase/CSV checks from the missing anchored comparison and 64 ordinary-integer controls. Its digit-count and measured-overflow CSV fields are not replayed. The all-width charge argument still lacks a complete Lean mapping, and periods divisible by 144 remain outside that particular obstruction. The exact damaged original is preserved; the historical reproduction description is not a new successful replay of the missing controls.

Historical reports, notes, scripts and checkpoints remain useful for avoiding duplicate work. The [archive catalog](../ARCHIVE.md) records material consolidated out of main, including rejected or too-heavy Lean drafts. A historical archived file is not a current registered source or a current passing build. Original dates and provenance should remain visible when newer indexes link to it.

## What would resolve the project

A positive decimal-existence result requires an explicit accepted family, not only an implication whose hypothesis has no known witness. The complete evidence chain is:

1. A canonical positive integer or a fully specified family of such integers.
2. Genuine ordinary reverse-and-add transitions, including both physical carry streams, end conditions and overflow alignment.
3. Every intermediate phase protected from palindromes.
4. A return that can be iterated indefinitely without exhausting any counter or guard.
5. A Lean endpoint covering the exact statement and the actual instance.

For the particular number 196, a further theorem must connect its actual orbit to that family, unless the proof instead establishes palindrome avoidance directly for every iterate of 196.
