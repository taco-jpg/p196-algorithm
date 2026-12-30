# Computation and frozen releases

Programs, exact inputs, outputs and releases are kept together by research topic. The [file inventory](../docs/FILE_INDEX.md) accounts for every current file; the [archive inventory](../docs/ARCHIVE_CONTENTS.md) also lists compressed members without rewriting historical packages.

| Area | Purpose |
| --- | --- |
| [decimal_frontier](decimal_frontier/) | Exterior, lattice, centre and clock programs and data, including dated rounds. |
| [neutral_band](neutral_band/) | Neutral-band computations and controls. |
| [new_structures](new_structures/) | Alternative templates, renewals and moving-wall investigations. |
| [chain_hunt_2026-11-11](chain_hunt_2026-11-11/) | Historical chain-hunt snapshot, consolidated here from the repository root. |
| [Complementary two-band templates](bands/complementary-two-band/) | Controls for the folded step and bounded template decisions. |
| [Multi-band carry interfaces](digit-carry/multi-band-interfaces/) | Checks for folded updates, interface charge and affine run growth. |
| [Base-20 neutral-band certificate](nondecimal/neutral-band/base20/) | Search, transfer equations, certificate data and independent replay. |
| [paper](paper/) | Computational exposition and paper material. |

Engine release ZIPs and `math_v*.zip` remain immutable. The offline prefix certificates in `math_v7.zip` are outside the active Lean build and retain their original resource requirements.

Read every computational outcome with its exact predicate, state bounds, caps, implementation and reproduction command. Finite UNSAT, UNKNOWN, resource timeout and an all-parameter proof are different outcomes. [CURRENT_STATE](../docs/CURRENT_STATE.md) identifies superseded search families. Identical controls and frozen snapshots are grouped by the duplicate inventory while retaining their provenance.

## Engine release history

The GPU engine that iterates the actual reverse-and-add orbit of 196. Each zip is a self-contained release with its own README.

| File | What it is |
| --- | --- |
| `196-Engine-Fixed.html` | browser engine page |
| `lychrel196_v3_cuda_metal_codex.zip` | engine release |
| `lychrel196_v4_bits.zip` | engine release |
| `lychrel196_v5.zip` | engine release |
| `lychrel196_v5_diag.zip` | engine release |
| `lychrel196_v6.zip` | engine release |
| `lychrel196_v6r.zip` | engine release |
| `lychrel196_v6r2.zip` | engine release |
| `lychrel196_v6r3.zip` | engine release |
| `lychrel196_v7.zip` | engine release |
| `math_v7.zip` | offline, Lean-verified width-7 and width-8 prefix exclusions (not on main, not built by CI); see the README inside |
| `lychrel196_v7r.zip` | engine release |
| `lychrel196_v8.zip` | engine release |
| `lychrel196_v8b.zip` | engine release |
| `lychrel196_v9.zip` | engine release |
| `lychrel196_v10.zip` | engine release (decimal pair sums in the warp windows; the production engine since 2026-10-20) |
| `paper/p196_computation_draft.md` | draft note on the engine and the production run (computation only); `paper/data/milestones.csv` has the checkpoint hashes |
| `math_v6.zip` | math package |

Computation is evidence about finitely many steps only; it does not prove anything about all times.

The offline verification description in this historical release table refers to the package's original recorded validation. Current active-source verification and archive limitations are documented in [VERIFICATION](../docs/VERIFICATION.md).
