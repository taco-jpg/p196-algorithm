# Lean formalizations

[Explore the subject packages](#subject-packages) · [Look up a declaration](#check-a-declaration) · [Run the verifier](#verify-a-change)

## Follow a proof

**Does 196 ever reach a palindrome?** The decimal question is open. The [first three steps](P196/Foundations/LychrelDigitSums.lean#L227-L231) give `196 → 887 → 1675 → 7436`.
The [definitions](P196/Foundations/LychrelDigitSums.lean#L116-L138) distinguish avoidance by 196 from the existence of *some* decimal seed.
[A proof for 196 would answer both questions](P196/Foundations/LychrelDigitSums.lean#L163-L165).

Read the hypotheses in each linked declaration. The reports below document the original module identities. Check [migration verification](../docs/VERIFICATION.md#current-active-verification) for coverage of the relocated sources.

### The orbit of 196

The [Orbit196Basics contract](registry.d/foundations/Orbit196Basics.json) contains two different statements.
[`no_palindrome_through_100`](P196/Foundations/LychrelDigitSums.lean#L239-L248) covers 101 terms, counting 196 at time zero.
[`digitSum_196_unbounded_after`](P196/Foundations/LychrelDigitSums.lean#L5271-L5275) says that for every bound `B` and starting time `s`, some term at time `t ≥ s` has digit sum above `B`. This allows individual terms to be palindromes.

### A finite automaton for 196

1. The [invariant principle](P196/Foundations/LychrelDigitSums.lean#L167-L176) calls for a set containing the seed, closed under the update and excluding palindromes.
2. The [Boolean checker and soundness theorem](P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean#L93-L110) require one-hot transitions, safety, successor closure and acceptance of the folded seed. The missing input is a certificate satisfying `hcheck`. [Contract](registry.d/automata/actual196/foldeddfa/Actual196BooleanCertificate.json) · [Original run](../reports/certificates/orbit196-boolean-dfa/evidence/verification.json)
3. [Candidate 110](P196/Automata/Actual196/FoldedDFA/NativeRefinements/Candidate110Closure.lean#L90-L107) accepts the seed but rejects the successor of an accepted word, violating closure.
4. [`passing_requires_46`](P196/Automata/Actual196/FoldedDFA/FortySixStateLowerBound/All.lean#L41-L51) requires **at least 46 states**. The [contract](registry.d/automata/actual196/foldeddfa/Actual196FortySixStateLowerBound.json), [original log](../research/automata/actual196-folded-dfa/evidence/gate46.log) and [endpoint audit](../research/automata/actual196-folded-dfa/evidence/check46.json) identify that statement. The [search report](../research/automata/actual196-folded-dfa/sixth-state/README.md) describes a separate computational bound of 49. Whether any certificate passes remains open.

### Constructing a decimal example

A **cap** specifies the boundary of a repeating digit pattern. To reuse a block of steps indefinitely, its final step must match the start of the next block.

- In [W20](../reports/boundaries/scalar-240/complete-raw-return-assembly.md), [`capsB`](P196/Boundaries/Scalar240/Core/Spec.lean#L81-L88) checks all 240 rows, including row 239 back to row 0. [`caps_lychrel_at_reserve`](P196/Boundaries/Scalar240/Assembly/AssemblySafety.lean#L62-L76) gives a positive decimal example for every reserve of at least one **if** those rows pass. Finding such rows remains open. [Contract](registry.d/boundaries/scalar240/assembly/Scalar240Assembly.json) · [Original run](../reports/boundaries/scalar-240/complete-raw-return-assembly/evidence/verification-fresh-e5c5b8d.json)
- In a different [684-row construction](../results/boundaries/spatial-three-left/width5-exclusion-history.md), [`no_left_caps684_width5`](P196/Boundaries/PeriodicCaps/PeriodicCapReturn/LeftFive.lean#L67-L75) excludes a width-five left root at each of three cuts of the specified pattern. Other widths remain outside the theorem. The [contract](registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicLeftFiveExclusion.json) retains an early pending description. The [original verification report](../reports/boundaries/periodic-caps/left-five-exclusion/evidence/verification.json) records the subsequent checks.

### A witness in base 20

Follow the [short result](../results/nondecimal/neutral-cycles/base-20-neutral-certificate.md) to the [construction and recovery history](../reports/nondecimal/neutral-cycles/base-20-neutral-certificate.md).
Here [`cert20_ok` through `exists_lychrel20`](P196/Nondecimal/NeutralBands/Base20/Certificate.lean#L60-L77) supply an explicit accepted cycle and a witness. The [registered statement](registry.d/nondecimal/neutral-bands/base20/Base20Certificate.json) uses base 20 throughout.

### Check a declaration

An **endpoint** is a Lean declaration named by a registry entry. From the repository root, try

```sh
python3 tools/research_catalog.py --query Fusion196.FortySix.passing_requires_46 --limit 1
```

Read the listed fragment's `endpoint_modules` map when present, or start with its `roots`. The module `P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.All` maps to [this file](P196/Automata/Actual196/FoldedDFA/FortySixStateLowerBound/All.lean).
Match the module name and digest in `source_modules_sha256` and the full declaration in `endpoint_audits` before applying a verification report. Use the [computation index](../docs/COMPUTATION_INDEX.md) for experiments and [research packages](../research/README.md) for earlier attempts.

With the corresponding modules built, inspect the types in Lean. The last theorem requires a passing certificate.

```lean
import P196.Foundations.LychrelDigitSums
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

#eval Lychrel196.step 196
#check Lychrel196.no_palindrome_through_100
#check DecimalUnboundedMass.digitSum_196_unbounded_after
#check Agent104.DFASafety.checkBooleanCertificate196_sound
```

## Subject packages

This is the active Lean 4.19.0 project. Canonical source paths follow mathematical subjects. Original authors, project identifiers and review status remain in the registry and migration metadata; selected public namespaces follow the reviewed subject hierarchy, with original identifiers retained in migration provenance.

| Package | Mathematical content |
| --- | --- |
| [Foundations](P196/Foundations/) | Decimal reversal, ordinary reverse-and-add, canonical words and foundational digit arithmetic |
| [Dynamics](P196/Dynamics/) | Predecessor fibers, exact word evolution, exterior maps and parameterized families |
| [DigitCarry](P196/DigitCarry/) | Carry chains, normalization, observation and reconstruction, digit sums and repeated blocks |
| [Orbit196](P196/Orbit196/) | Results about the particular orbit of 196, including residues and quantitative digit-sum growth |
| [Prefixes](P196/Prefixes/) | Prefix-exclusion frameworks and certificates, grouped by exact decimal prefix and proof stage |
| [Automata](P196/Automata/) | Folded-word dynamics, invariant-language interfaces, DFA bounds and Boolean encodings |
| [Periodic](P196/Periodic/) | Periodic templates, complete-block quotients, return clocks and affine cycles |
| [Bands](P196/Bands/) | Absorbing, neutral, lattice and multiband constructions and their limits |
| [Boundaries](P196/Boundaries/) | Cap compatibility, moving-wall seams, physical carries and closing-edge constraints |
| [Certificates](P196/Certificates/) | Sound finite checks, rank certificates, graph replay and return interfaces |
| [Obstructions](P196/Obstructions/) | Counterexamples, structural exclusions and limitations of proposed methods |
| [Nondecimal](P196/Nondecimal/) | Radix-specific constructions and controls outside decimal arithmetic |

The [combined physical migration map](../docs/history/physical_migration.json) is the authoritative record of original paths, current paths and reviewed byte changes. The [Lean subject migration fragment](../docs/audit/migrations/lean-subjects.json) preserves the earlier module mappings and substitutions. The [concurrent seam-228 source packet](../docs/audit/migrations/current-main-n228-62/README.md) records the additional 48 Lean modules and 14 registry fragments, including their [exact module mappings](../docs/audit/migrations/current-main-n228-62/module-mapping.json) and reversible edits. Generated certificate leaves remain separated by their mathematical prefix, stage and original finite partition.

The [result index](../docs/RESEARCH_INDEX.md) maps each group to its scope and roots. The [draft index](../docs/DRAFT_INDEX.md) separates source verification from independent scientific review. The [open-problem inventory](../docs/OPEN_PROBLEMS.md) is the authoritative list of remaining mathematical and exact-statement obligations. The [formalization backlog](../docs/FORMALIZATION_BACKLOG.md) is the generated document-coverage queue; unmatched documents are not counts of missing theorems. Verification policy stays in [registry.json](registry.json); all project contracts live in subject directories under [registry.d/](registry.d/). Each fragment contains one globally unique historical project key. Its physical filename describes the mathematics.

A checked conditional theorem does not supply a construction satisfying its hypotheses. A compiled source can still await independent mathematical review. Neither a directory name nor a migration record changes those statuses, and the original decimal 196 conjecture remains unresolved.

## Verify a change

Run from the repository root:

```sh
python3 tools/verify.py
```

This checks active registration, source restrictions, build, official kernel replay and endpoint axioms. Add `--report-json /tmp/p196-verification.json` to keep separate, explicit outcomes for each stage. It does not build sources hidden inside release ZIPs or old Git tags. [Verification evidence](../docs/VERIFICATION.md) records the exact checked identities. Renamed modules require newly built objects and official replay under their new identities; an old acceptance key must never be relabeled as a new one.

For a change:

```sh
python3 tools/verify.py --changed origin/main
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
```

A changed-only run scans all active source rules but builds and audits only affected dependencies. A paper is not formalized merely because it links to a compiling module: its actual hypotheses and conclusion must match the endpoint.

For a source-policy check without compilation, use `python3 tools/verify.py --rules-only`.
Its output is explicitly limited to source rules. `python3 tools/check_lean_evidence.py`
compares all active mathematical input bytes with the recorded mathematical-input manifest; it
also does not run Lean. Historical sources have a separate [archive audit and
isolated build guide](../docs/archive/LEAN_SOURCES.md).
