# Computation and frozen releases

Programs, exact inputs, outputs and releases are kept together by research topic. The [file inventory](../docs/FILE_INDEX.md) accounts for every current file; the [archive inventory](../docs/ARCHIVE_CONTENTS.md) also lists compressed members without rewriting historical packages.

| Mathematical subject | Programs and evidence |
| --- | --- |
| [Actual orbit of 196](orbit196/) | Browser and GPU engines, finite production data, releases, and computation paper. |
| [Digit and carry arithmetic](digit-carry/) | Carry transport, modular charges, interfaces, and exact finite controls. |
| [Prefix exclusions](prefixes/) | Prefix status tables and immutable offline certificate releases. |
| [Automata and invariant languages](automata/) | Folded transducers, regular invariants, SAT/CEGIS tools, and independent controls. |
| [Periodic constructions](periodic/) | Exterior clocks, lattice engines, periodic templates, and dated chain-search evidence. |
| [Bands and renewal](bands/) | Neutral and absorbing bands, protected finite-horizon families, and renewal experiments. |
| [Boundary and cap compatibility](boundaries/) | Moving walls, centre/junction censuses, period-76 seams, and cap constraints. |
| [Certificate frameworks](certificates/) | Symbolic and finite certificate checking and affine-word tools. |
| [Structural obstructions](obstructions/) | Exact scoped failure mechanisms, robust-exterior tests, and unsuccessful directions. |
| [Nondecimal constructions](nondecimal/) | Explicit controls and certificates in other bases, with each base kept separate. |
| [Dynamics](dynamics/) | Original reverse-and-add transformations and finite-return investigations. |
| [Complementary two-band templates](bands/complementary-two-band/) | Controls for the folded step and bounded template decisions. |
| [Multi-band carry interfaces](digit-carry/multi-band-interfaces/) | Checks for folded updates, interface charge and affine run growth. |
| [Base-20 neutral-band certificate](nondecimal/neutral-band/base20/) | Search, transfer equations, certificate data and independent replay. |

Engine release ZIPs and `prefixes/offline-releases/math_v*.zip` remain immutable. The offline prefix certificates in [math_v7.zip](prefixes/offline-releases/math_v7.zip) are outside the active Lean build and retain their original resource requirements.

Read every computational outcome with its exact predicate, state bounds, caps, implementation and reproduction command. Finite UNSAT, UNKNOWN, resource timeout and an all-parameter proof are different outcomes. [CURRENT_STATE](../docs/CURRENT_STATE.md) identifies superseded search families. Identical controls and frozen snapshots are grouped by the duplicate inventory while retaining their provenance.

## Engine release history

The GPU engine that iterates the actual reverse-and-add orbit of 196. Each zip is a self-contained release with its own README.

| File | What it is |
| --- | --- |
| [196-Engine-Fixed.html](orbit196/engine/browser.html) | browser engine page |
| [lychrel196_v3_cuda_metal_codex.zip](orbit196/engine/releases/lychrel196_v3_cuda_metal_codex.zip) | engine release |
| [lychrel196_v4_bits.zip](orbit196/engine/releases/lychrel196_v4_bits.zip) | engine release |
| [lychrel196_v5.zip](orbit196/engine/releases/lychrel196_v5.zip) | engine release |
| [lychrel196_v5_diag.zip](orbit196/engine/releases/lychrel196_v5_diag.zip) | engine release |
| [lychrel196_v6.zip](orbit196/engine/releases/lychrel196_v6.zip) | engine release |
| [lychrel196_v6r.zip](orbit196/engine/releases/lychrel196_v6r.zip) | engine release |
| [lychrel196_v6r2.zip](orbit196/engine/releases/lychrel196_v6r2.zip) | engine release |
| [lychrel196_v6r3.zip](orbit196/engine/releases/lychrel196_v6r3.zip) | engine release |
| [lychrel196_v7.zip](orbit196/engine/releases/lychrel196_v7.zip) | engine release |
| [math_v7.zip](prefixes/offline-releases/math_v7.zip) | offline, Lean-verified width-7 and width-8 prefix exclusions (not on main, not built by CI); see the README inside |
| [lychrel196_v7r.zip](orbit196/engine/releases/lychrel196_v7r.zip) | engine release |
| [lychrel196_v8.zip](orbit196/engine/releases/lychrel196_v8.zip) | engine release |
| [lychrel196_v8b.zip](orbit196/engine/releases/lychrel196_v8b.zip) | engine release |
| [lychrel196_v9.zip](orbit196/engine/releases/lychrel196_v9.zip) | engine release |
| [lychrel196_v10.zip](orbit196/engine/releases/lychrel196_v10.zip) | engine release (decimal pair sums in the warp windows; the production engine since 2026-10-20) |
| [paper/p196_computation_draft.md](orbit196/engine-computation/p196_computation_draft.md) | draft note on the engine and the production run (computation only); [paper/data/milestones.csv](orbit196/engine-computation/data/milestones.csv) has the checkpoint hashes |
| [math_v6.zip](prefixes/offline-releases/math_v6.zip) | math package |

Computation is evidence about finitely many steps only; it does not prove anything about all times.

The offline verification description in this historical release table refers to the package's original recorded validation. Current active-source verification and archive limitations are documented in [VERIFICATION](../docs/VERIFICATION.md).

## Preservation and reproduction

The [exact migration manifest](../docs/history/physical_migration.json) retains original paths, authorship identifiers, Git blobs, modes, and reviewed path transformations. Historical source snapshots, raw results, and release archives keep their original evidence status. Current commands live beside the programs they execute. The [retained 21-state recovery inputs](../reproduction/orbit196/twenty-one-state-certificate/) have a portable preservation check and an explicit original-layout export.
