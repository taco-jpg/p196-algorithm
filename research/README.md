# Research by subject

Research notes, saved source packages, computations, and original verification records are grouped by their mathematical subject. Start with the [current project state](../docs/CURRENT_STATE.md) for the status of the original conjecture and the [verification guide](../docs/VERIFICATION.md) for the acceptance requirements.

## Subject directories

| Subject | Research and evidence |
| --- | --- |
| Stationary automata | [Stationary triple graphs](automata/stationary-triple/) |
| Actual-196 folded automata | [Searches, finite obstructions, and reproduction evidence](automata/actual196-folded-dfa/README.md) |
| W20/T240 boundaries | [Column constraints, charges, and assembly](boundaries/w20-t240/) |
| Uniform caps | [Cap interfaces and recovery records](boundaries/uniform-caps/) |
| Uniform left boundaries | [Left228 constructions and reviews](boundaries/uniform-left228/) |
| Spatial boundaries | [Three684 source and assembly packages](boundaries/spatial-three684/) |
| Periodic caps | [Structural repairs and spatial integration](boundaries/periodic-caps/) |
| Finite certificate evidence | [Native22 saved-action evidence](certificates/native22/) |
| Prefix certificate review | [Prefix-chain audit](certificates/prefix-chain-audit/) |
| Carry histories | [History010](digit-carry/history010/) and [nongrowth](digit-carry/nongrowth/) |
| Finite returns | [T72/J24 numerical bridge](dynamics/finite-return/t72-j24-numerical-bridge/) |
| Obstructions | [Eight-bulk records](obstructions/eight-bulk/) |
| The orbit of 196 | [First-hit records](orbit196/first-hit/) and [overflow-B records](orbit196/overflow-b/) |
| Nongrowth windows | [Source histories and verification boundaries](orbit196/nongrowth-windows/source-history/README.md) |
| Periodic returns | [Cap-return construction](periodic/cap-returns/) |
| Prefix dynamics | [Forward invariants, cycle structure, and delay witnesses](prefixes/), with the [research overview](prefixes/sprint-overview.md) |

The corresponding active formalizations are in the [Lean subject tree](../lean/README.md). Mathematical write-ups are in [reports](../reports/README.md), and executable computations are in [calculation](../calculation/README.md).

## Reading saved packages

Read each package's own status, assumptions, and evidence before using its conclusions. A source draft, a failed run, a finite computation, and an accepted theorem retain their distinct meanings after relocation.

Files explicitly marked historical in the migration records retain their original bytes and provenance. Their internal paths and hashes refer to the original input snapshot. Moving such a file does not establish that its code compiles in the current tree or that its claims have passed current verification. Current compilation, replay, and axiom checks are separate requirements.

The [checkpoint migration record](../docs/audit/migrations/research-checkpoints.json) records the exact old and new paths, Git blobs, modes, and package provenance. The [prefix research migration record](../docs/audit/migrations/prefix-research.json) records the former sprint and numerical-return material, including which files remain historical and which received live path repairs.

## Adding work

Place new work under its mathematical subject. Name active files and directories for the result, construction, computation, or evidence they contain. Record authors, original runs, dates, and review history in the accompanying metadata. Keep a saved package's sources, manifests, logs, and original claim status together, and preserve failed or superseded evidence when adding a correction.
