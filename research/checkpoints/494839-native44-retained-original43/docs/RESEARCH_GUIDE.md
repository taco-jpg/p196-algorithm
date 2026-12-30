# Research guide

This guide describes the mathematical roles of the main research families. The exact statements remain in the Lean registries and the linked source notes. It is a guide to the current research, not a new proof or a claim that every historical paper statement has been formalized.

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

**Role:** these are actual restrictions on 196, not merely on an abstract model. They do not cover every possible palindrome. The cyclic backward abstractions for fourteen three-digit prefixes explain a limit of that particular prefix method; an abstract cycle is not a realized palindrome hit.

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

**Role:** a reachable compatible exterior is necessary for these certificate formats. No missing physical centre may be inferred from a row cycle, an abstract carry stream or a finite-width match.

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

The [N152 reachability theorem](../results/N152SeedReachability.md) proves that every accepted N152 seed orbit is disjoint from every iterate of 196: the former is divisible by 3, the latter never is. Thus a future N152 witness could establish decimal existence while still having no bearing on the 196 orbit. The N228 congruence-compatible seed selection removes that particular elementary obstruction but supplies no reachability proof.

**Role:** accepted-seam-to-ordinary-orbit soundness is formalized. The outstanding positive task is to construct and check one complete accepted seam family. No accepted N228 family, decimal witness or decision of 196 is present in these bridge results.

The [width-at-most-17 N76 exclusion](../results/N76SeamChainWidth17.md) is a bounded computation using uncertified UNSAT answers. Its hand port and solver encoder are not a complete Lean certificate. Widths at least 18 remain undecided by that result; its bounds cannot be transferred to N152, N228 or T72. [N76TenEdgeChain](../reports/N76TenEdgeChain.md) and [N76TerminalFourChain](../reports/N76TerminalFourChain.md) prove specified connected local blocks, with their missing entry/next-edge/closure obligations retained. Neither block is an all-time return.

### 7. General arithmetic and paper-proof conversion

The `Paper*` packages cover actual carry laws, root automata, run rewrites, centre flux, finite template graphs, counter budgets, symmetry, moduli and several complete classifications. They must be indexed by statement and model, not merely by an agent name. For example, the open-path root-factor theorem uses coefficients 0 through 18, whereas the older F1 language uses closed walks on positive coefficients; matching the automaton's title does not identify these theorems.

The existing [source inventory](../reports/PaperProofCoverage.md), [legacy audit](../reports/PaperProofLegacyAudit.md), [recent audit](../reports/PaperProofRecentAudit.md), and [automaton-family audit](../reports/PaperProofAutomatonAudit.md) already contain valuable semantic mappings. They distinguish complete mathematical conversion, partial supporting lemmas and unformalized numerical controls. Their original baseline counts are historical counts, not current repository totals.

**Role:** these results supply constraints and reusable proof machinery. A local identity does not become a decimal existence theorem without the physical realization and repeated-return argument required by the chosen format.

### 8. W20/V3 literal finite return

[V3JunctionClosure](../lean/registry.d/V3JunctionClosure.json) proves the original 72-edge cycle criterion. [V3FiniteReturnBridge](../lean/registry.d/V3FiniteReturnBridge.json) closes the previously separate finite-return-to-splice implication for the fixed rec0/W20 exterior, `V=[10,10,4]`, `C=[10,10]`, and a bounded length-24 junction. Its premise is equality of the **complete raw word** after 72 steps: outer count 8 remains fixed, inner count 32 becomes 38, and the same J24 returns.

The proof derives all intermediate factorizations, original local splices 和 the closing junction, then supplies a positive ordinary decimal Lychrel seed. It also reuses cycle soundness for the expanded junction at every permitted counter choice. [V3NumericalReturn](../results/V3NumericalReturn.md) now proves that the exact ordinary numerical 72-step endpoint equality is equivalent to the complete literal return in this family. Existing length and symmetry theorems supply the hypotheses of established bounded symmetric valuation injectivity; no extra length premise is imposed. The concrete returning J24 和 formal SAT encoder equivalence remain unresolved. Exact original endpoints are in [Bridge.lean](../lean/P196/V3FiniteReturnBridge/Bridge.lean), 和 the numerical equivalence is in [V3NumericalReturn/Bridge.lean](../lean/P196/V3NumericalReturn/Bridge.lean).

**Role:** this is a completed conditional reduction of a precise finite raw return to an all-time cycle. Constructing the returning junction remains open mathematics, rather than a missing proof of the already formalized implication.

## Canonical records for overlapping claims

The source presentations remain as provenance. Shared statements should be cited through these existing packages; repeated reports are not independent discoveries. The complete twelve overlap groups, including distinct N76/N152/N228 hypotheses and the V3 bridge reuse, are maintained in [coverage_annotations.json](catalog/coverage_annotations.json) and included in the catalog metadata.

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
