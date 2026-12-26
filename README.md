# P196 — the 196 reverse-and-add problem

**P196 remains unresolved.** The repository contains exact Lean results, paper proofs, computations and failed approaches. No accepted all-time decimal certificate in the current research establishes a decimal Lychrel number, and no result proves that the particular orbit of 196 avoids every palindrome.

The ordinary operation is `n → n + reverse_decimal(n)`: `196 → 887 → 1675 → 7436 → …`. Two questions must stay separate: whether **196** ever reaches a palindrome, and whether **some** decimal Lychrel number exists. A witness to the second question need not answer the first.

**Reorganized source candidate:** formal source, result notes, reports and computations follow the mathematical subject layout in the [Lean subject guide](lean/README.md) and [Repository structure](#repository-structure). The [physical migration map](docs/history/physical_migration.json) records original-to-current paths and reviewed edits. Public theorem identities retain their stated mathematical scope. **Acceptance of the renamed source tree is pending** the combined strict compilation, official kernel-replay and endpoint/axiom gates. The historical receipts below certify their recorded original inputs.

## Start here

| Need | Read |
| --- | --- |
| Understand the mathematics and how the major results relate to the goal | [Research guide](docs/RESEARCH_GUIDE.md) |
| See what is established and the exact remaining construction obligations | [Current research state](docs/CURRENT_STATE.md) |
| Find every registered result, its scope, Lean roots and exact endpoints | [Complete research index](docs/RESEARCH_INDEX.md) |
| Find unformalized claims, partial conversions and unresolved source mappings | [Central formalization backlog](docs/FORMALIZATION_BACKLOG.md) |
| Locate any source, computation, result note, report or checkpoint | [Complete file inventory](docs/FILE_INDEX.md) |
| Find reproduction folders and their reports | [Computation and sprint index](docs/COMPUTATION_INDEX.md) |
| Inspect the actual verification performed and its limits | [Verification record and instructions](docs/VERIFICATION.md) |
| Inspect frozen packages, including the offline Lean certificates | [Archive contents](docs/ARCHIVE_CONTENTS.md) |
| Recover older branches, proofs and unsuccessful attempts | [Research history](docs/archive/README.md) |
| Coordinate an active research direction and read current agent replies | [Current agent room: issue 481](https://github.com/taco-jpg/p196-algorithm/issues/481) |
| Check that every pre-organization file and content change is accounted for | [Preservation record](docs/PRESERVATION.md) |
| Inspect saved run manifests, checkpoint consistency and repaired reproduction paths | [Checkpoint audit](docs/CHECKPOINTS.md) |
| Maintain the single catalog and run the frozen independent audits | [Maintenance instructions](docs/MAINTENANCE.md) |

Current counts come from the [generated catalog summary](docs/catalog/summary.json), rather than manually maintained estimates. Registry groups, Lean files, endpoint registrations and distinct mathematical results are different units. A group may reuse another group's modules or endpoints.

## Historical verification and publication context

**Historical research snapshot `e879d8e8`:** **6,905 active Lean modules, 570 groups, 12,300 endpoint registrations and 11,703 distinct names** received complete exact-source build, official kernel-replay and endpoint-audit coverage. The [verification record](docs/VERIFICATION.md#current-active-verification) binds that snapshot's 7,177 mathematical inputs using the successful full 755 base and exact original changed-source gates; no single full execution of that historical tree is claimed. The separately checked historical archive at that snapshot covered 17 packages, 5,053 archived modules and 34 endpoints; full archive acceptance remained incomplete.

**Historical research map:** 885 curated source records preserved exact Lean correspondences, computations, unresolved claims and historical corrections. The [concurrent-source ledger](docs/audit/post_review_intake.json), [earlier pending binding](docs/audit/post_review_binding.json) and [eleven-module review](docs/audit/pending_intake_binding.json) remain preserved as historical observations; their exact newer source scopes were included in the accepted evidence for that snapshot. Current totals are regenerated from the same catalogs.

**Historical organization record:** published organization `0917dc08877b51075682104beba7dcd12ceeb643` changed no Lean source or registry contract. Its [latest source ledger](docs/audit/publication_current_sources.json), [90-file structural ledger](docs/audit/concurrent_publication_sources.json), [nine-file canonical-certificate ledger](docs/audit/publication_tail_sources.json) and [18-file safety ledger](docs/audit/latest_publication_sources.json) remain intact. [The evidence crosswalk](docs/VERIFICATION.md#parallel-published-evidence-through-0917) keeps its independent binding history alongside the recorded fourteen-execution composition. The 885 reviewed sources and 19 navigation clusters were recorded as single canonical entries in that historical catalog.

## Completed LEFT5 exclusion and RIGHT24 candidate interface

The [completed LEFT5 exclusion](results/boundaries/spatial-three-left/width5-exclusion-history.md), with its [nine kernel-checked numeric leaves](results/certificates/cap-exclusions/spatial-three-left-width5-kernel-certificate.md), excludes original 684-row LEFT caps whose root has width five at all three cuts. Its 61,731 candidate roots use the original physical boundaries and closing seam. The separate [RIGHT width-24 interface](results/certificates/cap-checkers/spatial-three-right-width24.md) turns a successful literal candidate check into a full 684-row right-cap theorem at cut two; it contains no accepted candidate. Saved query preparations, frame exports and native output remain distinct from a Lean witness. Other widths and a compatible cap pair remain open.

## Spatial-three cap restrictions now mapped

The [RIGHT exterior result](results/boundaries/spatial-three-right/exterior-suffix-restrictions.md) preserves complete 684-row physical acceptance and its actual closing edge: stated root suffixes force terminal 4, penultimate 1/10, the six-value third coefficient domain and the conditional `[d,1,1,4]` fourth domain. Separate [RIGHT](results/digit-carry/cap-charge/spatial-three-right-mod11.md) and [LEFT](results/digit-carry/cap-charge/spatial-three-left-mod11.md) modulo 11 laws give necessary free-cap charges at all widths and cuts. Their checked adapters require the complete paired cap checker. These results reuse 21 earlier dependency sources; they supply no cap pair or all-width impossibility. The 66-source 8f intake remains classified; three complete historical Lean packets outside the active import closure remain explicit canonical-integration obligations in the [backlog](docs/FORMALIZATION_BACKLOG.md).

The [RIGHT root-eight result](results/boundaries/spatial-three-right/first-eight-edges-root-heads.md) constrains the first free coefficient near the bulk through eight coherent actual edges, separately from terminal suffix restrictions. Its full 684-row consumer assumes one of three canonical cuts and positive root width, retains the genuine closing edge and actual tail carries, and supplies no cap witness. Eight additional source reviews preserve the failed binder variant, exact repair, external scalar controls and the still-separate seam-calculation correspondence.

The [RIGHT root-sixteen result](results/boundaries/spatial-three-right/first-sixteen-edges-root-pairs.md) supplies necessary two-coefficient domains of 27, 62 and four pairs at the three canonical cuts. It requires root width at least two and coherent actual sixteen-edge rows; its full 684-row consumer derives width preservation and retains the closing edge. It reuses `RightRootDomain` directly, while the separate root-eight theorem remains useful at positive width. Neither result supplies a returning cap; the saved JavaScript census remains separate from program/data equivalence.

## What the main research establishes

| Research family | Established contribution | What it does not yet supply |
| --- | --- | --- |
| Actual orbit of 196 | Prefix exclusions, finite initial nonpalindromicity, residue obstructions and digit-sum growth. [Details](docs/RESEARCH_GUIDE.md#1-results-directly-about-196). | Palindrome avoidance at every time for every remaining prefix. |
| Limits of actual-196 observations | Exact collisions at iterates 105, 602 and 10 exclude specified globally sound classifiers or closed safety invariants. [Exact scope](reports/orbit196/observation-obstructions/evidence/README.md). | An all-time conclusion about 196. Comparison integers are not asserted to lie on its orbit. |
| Actual-196 folded-DFA lower bound | Any full-word DFA accepting the actual coefficient seed, closed under the full update and excluding both original bad-word patterns needs at least **21 total states**. [Exact dependent certificate](reports/automata/folded-dfa/21-state-lower-bound/evidence/README.md) reuses the preserved [20-state certificate](reports/automata/orbit196-minimum-states/evidence/README.md). | An accepting invariant DFA, an optimal-state bound or a decision about 196. |
| DFA enlargement and exact-size refutation transfer | [DFAStatePadding](reports/automata/orbit196-state-padding/evidence/README.md) preserves acceptance of every original `Word`, closure, safety and the actual seed when enlarging `DFA N` to `DFA K` with `N <= K`. | The `23 <= N` consequence explicitly assumes a refutation of every original 22-state invariant; no such refutation or stronger unconditional lower bound is supplied. |
| Anchor normalization and query constraints | [Arbitrary-state normalization](reports/automata/orbit196-anchor-normal-form-general/evidence/README.md) fixes twenty labels while preserving the full language under original closure, safety and seed hypotheses. [The four-case representative](reports/automata/orbit196-anchor-normal-form/evidence/README.md) remains specific to `DFA 21`, reusing [QueryAssignments](reports/automata/folded-dfa/21-state-query-assignments/evidence/README.md). | No four-case restriction is imposed at 22 or larger state counts. Feasible cases, labelled refutations and an accepting invariant remain open; stronger-bound transfers retain their refutation premises. |
| Canonical Boolean certificate equivalence | [Canonical completeness](reports/certificates/boolean-certificate-completeness/evidence/README.md) combines the original [closure](reports/certificates/folded-closure-completeness/evidence/README.md) and [safety](reports/certificates/folded-safety-completeness/evidence/README.md) witnesses. At each same `N`, a closed/safe seed-accepting DFA exists iff the unchanged finite Boolean checker has a passing witness. | Neither existence claim is asserted. Boolean extraction retains valid alphabet/center premises; state renaming has a separate full-Word equivalence. |
| Native rows and typed CNF semantics | [Native vendor correspondence](reports/certificates/native-closure-row-completeness/evidence/README.md) handles both INIT views, the sentinel and exact native rows. [Typed clause completeness](reports/certificates/native-cnf-clause-completeness/evidence/README.md) gives conditional Boolean satisfaction under `Closed`, `Safe`, separately proved finite facts and every rule check; numeric transfer further requires equality of the entire relabelled clause list. | Concrete selected-instance correspondence, all its finite-fact proofs, a solver refutation or satisfying invariant. No new unconditional state bound or P196 verdict follows. |
| Actual-196 Boolean certificate interface | [Four finite checks](reports/certificates/orbit196-boolean-dfa/evidence/README.md)—one-hot transitions, safety rows, Horn closure and the exact 196 seed—imply the original `Decimal196Conjecture`. The 20-state wrapper reuses the existing lower bound; the saved candidate 110 fails closure. | A satisfying Boolean certificate. Nine additional checked positive steps through time 19 supply a finite prefix, not an all-time invariant. |
| Actual-196 positive-sample provenance | [The original `Closed` bridge](reports/orbit196/positive-sample-provenance/evidence/README.md) and actual seed acceptance force acceptance of represented orbit words, including eleven existing numerical checkpoints through time 602 and the saved 22/31-word collections. No `Safe` premise is needed. | An accepting safe invariant. External generator/data correspondence remains separate from the kernel-checked literals and implications. |
| Reuse of checked negative suffixes | [NativeSuffixCore](reports/automata/folded-dfa/shared-suffix-reuse/evidence/README.md) composes existing bad-chain, actual predecessor and forward-segment rejection evidence under the original predicates. | A new graph certificate, accepting invariant, numerical trajectory or stronger state bound. |
| Return-certificate frameworks | Exact implications from accepted physical template cycles to all-time ordinary reverse-and-add orbits. [Details](docs/RESEARCH_GUIDE.md#2-sound-certificate-formats). | An accepted decimal instance of those implications. |
| rec0 reference returns and 196 | Every complete 160-step rec0 returned seed has its whole ordinary orbit disjoint from 196. Under explicit reserve or shield assumptions, an actual orbit intersection would require `240 ∣ T` and `3 ∣ e`. [Exact scope](docs/CURRENT_STATE.md#exact-rec0-reference-return-target). | A returned centre or an orbit intersection. The 160-step route remains a conditional decimal-existence route. |
| rec0 T240 shield and executable certificates | [P8SharpShield240](reports/periodic/period-eight/sharp-240-step-shield.md) proves protection for every bounded centre at reserve at least 11 through 240 steps, reducing the complete target from q240-to-q243 to q11-to-q14 for the same centre. [P8ReturnReachability](reports/periodic/period-eight/return-reachability-from-orbit196.md) provides an executable checker with exact soundness and completeness for actual protected returns. | A returning centre or accepted concrete checker input. The conditional all-time implications do not supply either one or a connection to 196. |
| W20/scalar complete assembly | Every original accepted 240-row cap gives a complete return with gain 3 and ordinary all-time safety at every reserve >= 1. [Conditional Lean proof](reports/boundaries/scalar-240/complete-raw-return-assembly.md). [Acceptance composition](reports/boundaries/scalar-240/original-cap-acceptance.md) combines twelve 20-edge checks and exact row count using the original predicate. | An accepted cap. The implication supplies neither an unconditional decimal Lychrel seed nor a conclusion about 196. |
| W20/scalar T240 cap constraints | Necessary physical head, column, mass and charge constraints; conditional frozen-domain exclusions; rejection of eight specified saved projected representatives at width >= 5. [Exact scope](docs/RESEARCH_GUIDE.md#16-w20scalar-t240-cap-constraints). [FourthDomains](reports/boundaries/scalar-240/fourth-column-domains.md) certifies 561 phase triples and 130 projected pairs at width >= 4. [FifthDomains](reports/boundaries/scalar-240/fifth-column-domains.md) now completes the full necessary final domain and actual 240-edge consumer at width >= 5, with 2,067 full codes, 469 Fourth projections and 120 pair projections. Both retain the original physical predicate and closing edge, reusing [FifthPhysical](reports/boundaries/scalar-240/fifth-column-physical-projection.md) and [FifthSupport](reports/boundaries/scalar-240/fifth-column-sparse-support.md). [ChargeQuotient](reports/boundaries/scalar-240/whole-row-charge-quotient.md) retains its separate bounded width-23 interface. | An accepted width >= 23 cap. External intermediate/edge census, producer equivalence, frozen masks and alternative cap families remain separate. |
| W20 complete-pair support | One actual complete outer/inner block pair preserves every field through the existing clock-zero physical-carry/charge support calculation. [Verified report](reports/boundaries/scalar-240/paired-end-support.md). | A concrete table application without its original mask-fit, charge, boundary and complete-block membership premises; a cap witness or unconditional cut. |
| W20 original outer-prefix obstructions | For original `capsB` and width at least 3, [OuterThird51](reports/boundaries/scalar-240/phase51-outer-third-nine-exclusion.md) excludes outer value 9 at 51/131/211; [OuterThird49](reports/boundaries/scalar-240/phase49-outer-third-obstruction.md) excludes the full prefix `[10,6,2]` at 49/129/209 using actual suffix carries. | A global third-value-2 exclusion without the separate full-prefix implication; an accepted cap or P196 verdict. |
| W20 original second/third support | [OuterSecondDomains](reports/boundaries/scalar-240/outer-second-coefficient-domains.md) proves phase 53/57 necessary second domains at width >= 2; [OuterJoint53To61](reports/boundaries/scalar-240/phase53-through61-joint-support.md) proves the coupled phase 53 second/third restriction through eight original edges at width >= 3. | A complete cap or a sufficiency theorem for every retained pair. Diagnostic census, software equivalence and solver effects remain separate. |
| Neutral-wire and fixed-template obstructions | Scoped impossibility results that rule out particular previously searched families. [Details](docs/RESEARCH_GUIDE.md#3-neutral-wire-and-fixed-template-obstructions). | A global impossibility theorem for decimal Lychrel numbers. |
| Lattice/exterior/centre research | Reachability reductions, bounded and all-period exclusions, and precise remaining physical-centre obligations. [Details](docs/RESEARCH_GUIDE.md#4-period-8-lattices-centres-and-exterior-searches). | A complete compatible repeated return. |
| X07 renewals | Constructive parameter-uniform ordinary returns, exact rigidity and nonrestart results. [Details](docs/RESEARCH_GUIDE.md#5-x07-exact-renewals). | An indefinitely repeatable nondepleting composition. |
| Uniform finite-cap construction | A checked pair of 228-row caps gives original `First228` and an ordinary Lychrel implication with both counters >= 2. Gluing, the aligned converse and necessary accounting are formalized; a sufficient 114-row RIGHT interface leaves all 228 LEFT obligations intact. [Guide](docs/RESEARCH_GUIDE.md#uniform-finite-caps). | A compatible cap pair with a kernel-checked `capsB=true` certificate. |
| Periodic physical caps | [Spatial-three](results/boundaries/spatial-three/n228-right-cap-mass-obstruction.md) has no finite right cap returning in exactly 228 steps at any cut. [Spatial-eight](results/boundaries/spatial-eight/n228-bulk-b-charges-peeling-covariance.md) has necessary charges and conditional peeling; the [intake map](research/boundaries/periodic-caps/spatial-bulk-integration-20261224/README.md) links the shared physical interfaces. | A general exclusion of other bulks/periods. Spatial-eight still needs short-cap exclusion and forced wider bulk heads; conditional reset-tile assembly needs accepted caps. |
| N76 / N152 / N228 assemblies | Conditional accepted-seam-to-ordinary-orbit bridges, necessary constraints and normalization lemmas. [Details](docs/RESEARCH_GUIDE.md#6-n76-n152-and-n228-moving-wall-assemblies). | One fully accepted seam family, including the last-to-first edge. |
| Arithmetic and paper conversions | Exact supporting theorems and documented partial or complete statement mappings. [Details](docs/RESEARCH_GUIDE.md#7-general-arithmetic-and-paper-proof-conversion). | Automatic coverage of every computation or incidental claim in a paper. |
| Longer physical cap returns | [PeriodicCapReturn](results/boundaries/periodic-caps/longer-physical-return-interfaces.md) composes actual open blocks and gives the positive-period cap-to-orbit implication. Spatial-three right returns over `228*n` require `3 ∣ n`; a complete 684-row checker retains 683-to-0. | A compatible accepted cap pair. The residue restriction is necessary, not an existence or minimum-period theorem. |
| Structural cap dynamics and root domains | [Exact dynamics, fixed-bulk-width transport and necessary domains](docs/RESEARCH_GUIDE.md#structural-cap-dynamics) retain actual physical boundaries. Spatial-three restrictions use 684 independent rows; the two uniform phase-three domains use the separate original 228-row cap. | The [completed LEFT5 exclusion](results/boundaries/spatial-three-left/width5-exclusion-history.md) excludes root width five at all three cuts. Other widths and a compatible accepted cap pair remain open. |
| Universal actual-196 DFA constraint | [UniversalStateConstraint](reports/automata/folded-dfa/universal-state-constraint/evidence/README.md) forces the stated disjunction of two state inequalities for every state count under original seed, closure and safety hypotheses. | An accepting invariant; neither inequality is separately forced by this disjunction. |
| V3 refills and P8 insertion shields | Exact physical continuation, scoped return obstructions and parameter-uniform reductions. [V3](docs/RESEARCH_GUIDE.md#11-v3-junctions-actual-ports-and-refill); [P8](docs/RESEARCH_GUIDE.md#12-p8-insertion-and-sharp-shields). | An indefinitely renewable source domain or the required complete returning centre. |

In particular, the N228 construction remains **conditional on actual first-228 acceptance**. The compatible scalar cycle and congruence conditions do not prove that its seam exists. The N152 reachability theorem separates that route from the orbit of 196: accepted N152 seed orbits are disjoint from 196's orbit. The checked [rec0 return results](reports/periodic/period-eight/return-reachability-from-orbit196.md) likewise separate every complete T160 rec0-return seed from 196, and derive a necessary 240-step clock for a protected rec0 return whose orbit intersects 196. They also give exact numerical-return and executable per-seed finite-trajectory certificate interfaces. The checked [T240 shield](reports/periodic/period-eight/sharp-240-step-shield.md) reduces its complete reference target from reserve 240 to 11 for the same centre; a complete returning centre is still missing. See the exact statements in the [current checkpoint](docs/CURRENT_STATE.md).

## How to interpret status

- **Registered Lean result:** exact declarations and hypotheses are specified in the endpoint registry. The [verification record](docs/VERIFICATION.md) separately states what was compiled, replayed and axiom-audited.
- **Registered draft:** formal source retained from earlier research, explicitly marked as a draft. Compilation does not constitute independent review of its relevance or exposition.
- **Partial formalization:** only the identified subset of a source has a confirmed Lean correspondence. Additional counts, numerical controls or stronger paper claims remain separate.
- **Paper proof / computation:** preserve the stated assumptions, finite bounds and reproduction instructions. Neither label alone establishes a Lean theorem.
- **Conjecture / failed approach / historical checkpoint:** retain the original scope and date. A failed route can contain useful proved obstructions; a timed-out search is undecided.

The existing [paper source inventory](reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md), [legacy statement audit](reports/verification/paper-coverage/legacy-statement-audit.md), [recent audit](reports/verification/paper-coverage/recent-statement-audit.md), [automaton audit](reports/verification/paper-coverage/automaton-family-statement-audit.md), [adjacent-transfer coverage](reports/automata/adjacent-ones/fourth-fifth-column-transfer-counts.md) and [interval-preimage coverage](reports/automata/carry-transducers/exact-interval-preimages-formalization.md) feed the same backlog, alongside the maintained [curated source reviews](docs/catalog/coverage_annotations.json). A matching filename or a link to a Lean project is a navigation hint, not proof that every sentence in a report has been formalized. The catalog preserves exact qualifications and unresolved statements alongside confirmed correspondences.

The [statement-audit records](docs/catalog/audits.json) preserve exact qualification rows; the [endpoint index](docs/catalog/endpoints.csv) maps each distinct declaration to all registered owners. Query the existing catalog with `python3 tools/research_catalog.py --query NAME`. Nineteen linked claim-navigation clusters include five W20 subgroups, not additional independent results.

## Repository structure

| Location | Responsibility |
| --- | --- |
| `lean/P196/` | Active formal source, foundations and explicitly marked draft families, grouped by mathematical subject. Current imports follow the canonical module paths. |
| `lean/registry.json`, `lean/registry.d/` | Canonical result contracts: scope, modules, roots and endpoints. |
| `results/` | Short scoped result notes. |
| `reports/` | Paper proofs, detailed explanations, semantic coverage audits and research reports. |
| `calculation/` | Reproduction programs, data, computational evidence and immutable releases. |
| `reproduction/` | Reproduction packages, inputs and instructions organized by mathematical subject. |
| `research/prefixes/`, `research/certificates/prefix-chain-audit/` | Historical sprint packages with recorded status and original-path provenance. |
| `docs/` | Current navigation, checkpoint, generated catalogs and marked historical coordination records. |
| `tools/` | Verification and index maintenance. |

The [legacy results narrative](docs/history/research/legacy-results.md) preserves earlier theorem statements and explanations. The complete current registry view is generated in [RESEARCH_INDEX.md](docs/RESEARCH_INDEX.md). The [file catalog](docs/catalog/files.csv) accounts for every current source file; [compressed archive member records](docs/catalog/archives.csv.gz) additionally account for content inside releases. The [maintenance guide](docs/MAINTENANCE.md) explains how the catalog, curated coverage and verification evidence stay synchronized.

## Verify and maintain

Requirements: Python 3, Git and the pinned Lean 4.19.0 toolchain. The Lean project does not require Mathlib.

```bash
python3 -m unittest discover -s tools -p 'test_*.py'
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/audit_checkpoints.py --check
python3 tools/audit_preservation.py --check
python3 tools/verify.py
```

The Lean verifier checks active source rules, builds the project, replays built declarations with `lean4checker`, and audits registered endpoints against the allowed axioms. A full fresh build can be expensive. Its success applies to active registered sources, not automatically to the immutable archive packages or old Git tags.

For a change, regenerate the indexes and check the affected Lean dependency closure:

```bash
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/audit_checkpoints.py --check
python3 tools/audit_preservation.py --check
python3 tools/verify.py --changed origin/main
```

A result explicitly labeled **changed-only** is not a full-build pass. Changes to verification policy, the verifier, the toolchain or Lake configuration force the full gate even when `--changed` was requested. The verification record must identify the actual scope and retain incomplete or failed outcomes. All unique historical research stays recoverable through current sources, frozen releases or the [documented archive tags](docs/archive/README.md).

The [organizational audit](docs/audit/history/organization/organization-2026-12-23.md) records the
independent preservation review, tested code consolidations, recovered replay
scripts, and the separate status of archived Lean sources. These records do not
upgrade finite computations or unresolved paper mappings to proved results.
