# Open problems and formalization obligations

**P196 and decimal Lychrel existence remain unresolved.** This page is the single authoritative entry point for current mathematical and exact-statement formalization obligations. Each row below identifies the missing assertion or witness, its existing source and formal correspondence, and the hypotheses that must remain explicit. The linked source reviews retain finer clause-level qualifications.

The generated [FORMALIZATION_BACKLOG](FORMALIZATION_BACKLOG.md) is a **document-coverage queue**. Its unmatched-document counts are not counts of unproved theorems, and a missing document-to-endpoint mapping is not evidence that the statement is false or absent from every Lean file. The [coverage annotations](catalog/coverage_annotations.json) and [statement audits](catalog/audits.json) preserve reviewed, partial, unreviewed, incorrect and failed classifications. An unreviewed claim must receive a statement-level review before it becomes a mathematical obligation or an accepted result.

## Authoritative obligation table

| Obligation | Missing exact assertion or construction | Source and established statement correspondence | Hypotheses and current boundary |
| --- | --- | --- | --- |
| **196: all-time conclusion** | Prove palindrome avoidance for every ordinary reverse-and-add iterate of 196, or exhibit an actual palindrome hit. | The [actual196 Boolean-certificate interface](../reports/certificates/orbit196-boolean-dfa/evidence/README.md) proves a conditional route to `Lychrel196.Decimal196Conjecture`; the [research guide](RESEARCH_GUIDE.md#1-results-directly-about-196) records the original seed and finite-prefix results. | The full seed `([7], some 18)` represents `step 196 = 887`, with 196 handled separately. A passing certificate must satisfy the original closure, safety and seed checks. A finite prefix, residue obstruction or necessary DFA state bound is not an all-time invariant. No satisfying certificate is supplied. |
| **Decimal existence: accepted instance** | Supply a concrete accepted base-10 certificate, its canonical positive seed, every physical transition, every intermediate nonpalindrome guard and indefinitely sustainable counter growth. | `P196.Certificates.Returns.CertificateToLychrel.Admissibility.certificate_existence_of_check` and the [sound certificate formats](RESEARCH_GUIDE.md#2-sound-certificate-formats) already provide conditional soundness. | The missing instance must satisfy the exact registered checker, not a relaxation or a numerical analogue. Positive controls in other bases do not supply a decimal witness. The established implication is not itself a missing theorem. |
| **First228: physical witness** | Construct and check one complete original first-228 seam family, including edge 227 to 0. | The [N228CycleLift registry](../lean/registry.d/boundaries/seam228/cycle-lift/N228CycleLift.json) and the [moving-wall assembly account](RESEARCH_GUIDE.md#6-n76-n152-and-n228-moving-wall-assemblies) retain `N228Construction.lychrel_from_first228` and the accepted-seam-to-ordinary-return route. | The three 76-phase laps remain independently indexed. The complete edge ledger, minimum counters `(2,2)`, gains `(3,18)`, normalization and nonpalindrome conditions must all apply to the same actual instance. Scalar residues, width normalization and compatible local domains do not construct that instance. |
| **First228: source-to-physical realization** | For any proposed external strip, supported path or serialized solver state, prove its exact correspondence to the original physical seam data before applying the accepted-seam theorem. | [Same-source cell join](../reports/boundaries/seam-period-228/same-source-cell-join.md) and [actual eight-field row support](../reports/boundaries/seam-period-228/actual-eight-field-row-support.md) provide conditional component mappings. | Retain all 76 eight-field tuples, both decimal-normalization relations, shared digit sums, physical carry bits, masks, boundary memberships and shared-variable consistency. A path in a relaxation does not by itself prove serialization correctness, a First228 witness or an ordinary decimal orbit. |
| **196: entry into a conditional family** | If a decimal witness family is constructed, prove that the actual orbit of 196 enters that exact family, unless a separate direct all-time proof is supplied. | The [N152 disjointness theorem](../results/boundaries/seam-period-152/seed-disjointness-from-orbit196.md) and the [project resolution criteria](RESEARCH_GUIDE.md#what-would-resolve-the-project) keep existence separate from entry. | Accepted N152 seed orbits are disjoint from 196 by divisibility by 3. N228 congruence compatibility removes only that elementary obstruction; it is not a reachability theorem. No generic return implication supplies entry into its own premise. |
| **X07: indefinite renewal** | Construct a physically guarded, nondepleting composition that restores the required guard indefinitely. | The [X07 source-by-source account](RESEARCH_GUIDE.md#5-x07-exact-renewals) records `PaperX07Renewal.guarded_eleven_addition_doubling`, proved short returns, next-exit results and predecessor obstructions. | The eleven-addition theorem retains even width at least 42 and its exact ordinary transitions. Scoped nonrestart results exclude the stated immediate repetitions; they do not settle every indirect composition. A single parameter-uniform renewal is not yet an all-time witness. |
| **X07: two four-addition source theorems** | Establish the exact all-parameter ordinary/carry statements and intermediate safety of the two four-addition paper families, or record a concrete correction to those statements. | [Four-addition bridges](../results/dynamics/repunit-quotients/complement-piston-four-addition-bridges.md) and the [source conversion audit](../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) identify the missing correspondence. | Finite controls and the separate proved three- and eleven-addition packages do not discharge these two statements. Preserve each original guard and parameter domain; no new proof or counterexample is asserted here. |
| **X07: stronger gauge compatibility claims** | Review and establish the arbitrary-gauge and complete known-family compatibility-graph claims at their exact stated scope. | [Gauge-return closure](../results/dynamics/repunit-quotients/gauge-return-closure.md) contains the stronger paper claims; the [five-step gauge registry](../lean/registry.d/dynamics/repunit-quotients/five-step-gauge/RepunitQuotientFiveStepGauge.json) identifies the already formalized explicit family. | `X07FiveReturnGauge.return_all_h_nonpal` is an established explicit-family result. It does not supply the entire stronger graph or an indefinitely repeatable composition. The stronger claims keep their reviewed paper status until exact correspondence is supplied. |
| **Finite CNF: conditional transport to an actual instance** | Supply concrete numeric identifiers, equality of the entire ordered relabelled CNF, proofs of every selected external fact, and the appropriate complete solver-proof or witness lifting. | [Native CNF clause completeness](../reports/certificates/native-cnf-clause-completeness/evidence/README.md) proves generic semantic transport from original `Closed`, `Safe`, explicit `FactsSound` and checked rule shapes. | Preserve all clauses, literal polarities and the original fact hypotheses. Generic clause semantics, a native solver message or partial table correspondence does not establish a selected refutation, a satisfying invariant, a new unconditional state bound or P196. |
| **Remaining exterior, centre and cap cases** | Resolve only the exact still-open predicate/width/clock/cap cases identified in the current synchronization account, retaining explicit construction or bounded-exclusion scope. | The [December synchronization audit](../reports/overview/open-problems-sync-2026-12-23.md) and the [period-8/exterior guide](RESEARCH_GUIDE.md#4-period-8-lattices-centres-and-exterior-searches) distinguish superseded tasks from remaining ones. | Preserve original closure edges, physical carries, width assumptions and UNKNOWN outcomes. Completed LEFT5, fixed-format no-go results and other scoped exclusions must not be rerun as open tasks or extended to unrelated families without proof. |
| **Legacy binary block-code claim** | Resolve the exact open source statement or establish its complete existing Lean correspondence before treating it as formalized. | The [legacy statement audit](../reports/verification/paper-coverage/legacy-statement-audit.md) treats REPORT_209 / REPORT_219 as one claim cluster; the [overlap account](RESEARCH_GUIDE.md#canonical-records-for-overlapping-claims) records the shared ownership. | Repeated exposition is not a second theorem or a complete Lean mapping. Retain the audit's qualification; this table does not promote the paper claim to a proved or disproved result. |

### How an obligation is closed

A mathematical obligation closes only with the exact assertion, hypotheses and source/statement correspondence recorded here or in its linked clause-level review. A native build, kernel replay or axiom audit establishes acceptance of the supplied source statements; it does not supply a missing witness, discharge an unstated hypothesis or establish whole-paper formalization. Current native source counts and accepted execution scopes belong in [VERIFICATION](VERIFICATION.md#current-active-verification), not in the obligation count.

A formalization claim must name the canonical declaration and defining source, retain every conditional premise, and identify which source clauses are covered. Incorrect statements remain linked to their corrections; failed executions and UNKNOWN searches remain failures or unknown outcomes. Unreviewed documents stay in the document-coverage queue until reviewed. No blanket completeness claim is inferred from this table.

## Superseded tasks and positive controls

The old E1 key-free exterior task has later period-at-most-32 coverage; do not repeat it unchanged. Several original E2 clocks have been decided; the December audit lists the precise remaining dense streams. The former fixed-q T12 target is excluded in the scoped [T12 no-return result](../results/obstructions/tstar-renewal/all-multiples-template-return.md). Known neutral p11/p12 wires have later [formal no-go certificates](../results/certificates/moving-walls/format-and-wire-obstructions.md). Different formats and explicit exceptions remain separate problems.

The [base-6 Hughes certificate](../results/nondecimal/base6/hughes-neutral-cycle.md) supplements the historical list of nondecimal controls below. A positive control in another base does not give a decimal instance. Likewise, [N152 accepted seed orbits are disjoint from 196's orbit](../results/boundaries/seam-period-152/seed-disjointness-from-orbit196.md), so that route addresses decimal existence separately from P196.

## Historical task list — 2026-10-28

The original list is preserved below for provenance. Its assignments, proposed replay criterion, counts and unfinished-task labels are historical; current status comes from the overview and linked checkpoint above.

### Original October overview

Goal: a reverse-and-add orbit in base 10 that never reaches a palindrome. The proof method is a *certificate*: a
finite cycle of template-to-template steps, checked once and sound for every length (`lychrel_of_cycle`,
`lychrel_of_lcycle`). Certificates exist, with Lean proofs, in bases 2, 4, 8, 9, 11, 13, 16, 17, 20, 26, 32. **Base 10 has none.**

Labels: LEAN-VERIFIED / COMPUTED / PAPER PROOF / UNDECIDED. Every item below is UNDECIDED unless stated.

## What is already known (do not redo)

- Neutral-band format (`Agent120.Neutral.cycleOK`): the exterior B evolves alone and sends two bit streams (carry, overflow)
  to the centre C. Decimal single-band exteriors exist only for periods 11 and 12 (up to period 24, COMPUTED); no centre
  exists for p11 with 1 or 2 laps or p12 with 2 laps, at any length (COMPUTED, `cauto_fast`). All laps and widths on
  these exteriors (p11, p12, p22) are closed as well (`results/bands/uniform/neutral-band-no-cap-all-periods.md`; total all-orbit no-go in
  `results/certificates/multicounter-junctions/quotient-vass-soundness-and-obstructions.md`), so no more p11/p12 centre searches are needed. See
  `calculation/bands/neutral/README.md`. Further unreviewed claims about this route (centre width, overflow count) sit in
  128 closed pull requests, kept as tags `archive/2026-10-28/*`; treat them as unverified.
- Absorbing / lattice format (`lean/P196/Bands/Absorbing`, `lean/P196/Nondecimal/Base13/AbsorbingBand`, `lean/P196/Bands/Lattice`, `reports/nondecimal/base9/periodic-lattice-certificate.md`): needs no
  centre when the lattice is self-mirror and m divides S. Found and Lean-verified in bases 9 and 13. In bases 5..31 and
  overflow period <= 12 nothing else exists (COMPUTED). Decimal: no reachable self-mirror lattice with m | S for any period
  up to 24 that the automaton decides (self-mirror lattices exist as cyclic row-map orbits, reachability is the obstruction); capped streams are dense words such as (10)^8, (1000)^6, 101010100101010100.
- Decimal period-8 exterior (g = 10101010) has lattice SCCs of period 20 and 48 (S = 4), p = 12 has m = 9 (S = 3). These are
  periodic exteriors that **need a periodic centre ("kink")**. Exhaustive search finds none of half-width <= 5 (p=8, p=12)
  and <= 7 (neutral p=11, p=12). Wider centres UNDECIDED. Code: the former `lattice_kinks` corpus is organized across [boundary](../calculation/boundaries/), [digit/carry](../calculation/digit-carry/) and [dynamics](../calculation/dynamics/) subjects; see the [computation guide](../calculation/README.md).
- Prefix method: 5,808 of 9,000 four-digit palindrome prefixes excluded in Lean. It cannot prove existence; ignore it.

## Tasks (claim one in issue #474 before starting)

- **K1 Centre existence for the period-8 lattices (the main difficulty).** Decide whether a time-periodic centre exists
  between the period-8 exterior lattices and their mirror, for half-width 8, 9, 10, ... Needs a smarter search than the
  current DFS (cost x10 per width): SAT/SMT, transfer-matrix / automaton on the centre column, or symbolic reasoning.
  Output: a certificate (then replay with big integers >= 20,000 steps and Lean-check) or an exact no-go for the
  stated widths.
- **K2 Wall-speed argument.** Prove or refute: the defect front between lattice and mirror advances at most c positions per
  step, so a centre of bounded width can never close. A proof for all widths would kill the period-8 route; a counterexample
  is a centre. Use the lifetime tables of the kink search as data. Output: PAPER PROOF with every table value checked.
- **E1 Exterior census beyond p = 24.** Position automaton (`calculation/periodic/lattice-search/position-automata/bauto*`):
  remove the 127-bit state key (it skipped 560 streams), rerun p <= 24, then p = 25..32. Output: the list of exterior
  cycles, all primitive, each replayed with big integers; DECIDED / CAPPED per stream.
- **E2 Capped dense streams.** (10)^8, (1000)^6, (10)^12, 101010100101010100 and the other capped words: decide them
  (backward cone, symmetry reduction, better pruning).
- **F1 New formats.** Templates with two or more bands, or a periodic band with a quasi-periodic centre, that cover the
  decimal data. Output: a format with a soundness theorem in Lean and a base where it finds a certificate (a control),
  then the decimal search in it.
- **F2 Families.** A parametric certificate for infinitely many bases (the bases 9 and 13 certificates, or the known power-of-
  two ones) with a Lean proof for all parameters. Bases 7, 19, 22, 25 have none for overflow period <= 12 (COMPUTED).
- **V1 Independent check of a claimed certificate** when one appears (task for the second agent, not before).

Nothing in this file is a claim that base 10 has or has no certificate.
