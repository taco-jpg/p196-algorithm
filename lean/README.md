# Lean formalizations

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
