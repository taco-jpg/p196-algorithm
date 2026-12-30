# Computation and frozen releases

[Project overview](../README.md) · [Mathematical results](../results/README.md) · [Lean formalizations](../lean/README.md) · [Computation index](../docs/COMPUTATION_INDEX.md)

This is the entry point for executable searches, exact inputs, recorded outcomes and reproduction instructions. **No computation here settles decimal 196 by itself.** For a theorem or accepted certificate, follow its associated Lean source and verification receipt.

## Find a calculation by mathematical question

| I want to study… | Start here |
| --- | --- |
| The actual orbit of 196, orbit statistics and template lifetimes | [Orbit calculations](decimal_frontier/orbits/); [engine releases](#engine-release-history) |
| Finite automata, folded-word safety and invariant languages | [DFA synthesis and tests](dfa_invariant/README.md); [regular and morphic language experiments](new_structures/automata/) |
| Exterior carry states, rooted paths and finite censuses | [Exterior census](decimal_frontier/exterior_census/); [later exterior censuses](decimal_frontier/exterior-censuses/); [exterior roots](decimal_frontier/exterior-roots/); [reachability](decimal_frontier/exterior-reachability/); [robust exterior](robust_exterior/) |
| Neutral or absorbing bands and centre dynamics | [Neutral-band search](neutral_band/README.md); [band centres](decimal_frontier/band-centres/); [periodic centres](decimal_frontier/periodic-centres/); [period-eight centres](decimal_frontier/period-eight-centres/); [hybrid centres](decimal_frontier/hybrid_centres/); [alternative band constructions](new_structures/bands/); [complementary two-band templates](bands/complementary-two-band/) |
| Lattice seams, moving walls and coupled counters | [Lattice formats](decimal_frontier/lattice_formats/); [lattice kinks](decimal_frontier/lattice_kinks/); [period-12 seams](decimal_frontier/period12-seams/); [period-76 boundary calculations](boundaries/seam-period-76/); [physical boundaries](new_structures/boundaries/); [multi-counter junction runbook](multi_counter_junction/README.md); [moving walls](moving_wall/), [wide walls](moving_wall_wide/) and [nested bands](nested_band/) |
| Renewal, inverse dynamics, periodic returns and rooted T-star | [Renewal calculations](dynamics/renewal/); [inverse dynamics and renewal](new_structures/dynamics/); [periodic structures](new_structures/periodic/); [rooted T-star](new_structures/rooted-tstar/); [clocked interface towers](decimal_frontier/clocked-interface-towers/) |
| Digit arithmetic, exact checkers and exclusions | [Multi-band carry interfaces](digit-carry/multi-band-interfaces/); [digit and carry arithmetic](new_structures/digit-carry/); [decimal column encoding](new_structures/DecimalColumnEncoding/); [certificate controls](new_structures/certificates/); [obstructions](new_structures/obstructions/); [theory calculations](decimal_frontier/theory/) |
| Certificates in bases other than 10 | [Base-20 neutral-band certificate](nondecimal/neutral-band/base20/); [other base certificates](neutral_band/bases/) |
| Historical search packages and writing | [Chain-hunt snapshot (2026-11-11)](chain_hunt_2026-11-11/README.md); [paper and engine material](paper/); [decimal frontier context](decimal_frontier/README.md); [alternative structures subject map](new_structures/README.md) |

For an exact script, input, output, or corresponding report, use the [computation index](../docs/COMPUTATION_INDEX.md). To locate a former filename after the reorganization, use the [historical path lookup](../docs/history/README.md#find-a-renamed-source). The [file inventory](../docs/FILE_INDEX.md) accounts for current files and the [archive inventory](../docs/ARCHIVE_CONTENTS.md) includes compressed members without rewriting historical packages.

## Start with a small replay

From the repository root in a complete checkout with Python 3:

```sh
# Validate the Python neutral-band checker against saved certificate controls.
python3 calculation/neutral_band_search.py selftest

# Independently replay the saved base-20 certificate (finite 400-step control).
python3 calculation/nondecimal/neutral-band/base20/base20_replay.py --selftest --certificate calculation/nondecimal/neutral-band/base20/cert20.json --orbit-steps 400
```

The first should report `SELFTEST PASSED`. The second checks 401 template matches and zero palindromes in 400 ordinary **base-20** steps; see the [result](../results/nondecimal/neutral-cycles/base-20-neutral-certificate.md) and [full report](../reports/nondecimal/neutral-cycles/base-20-neutral-certificate.md). These are arithmetic reproduction controls, not fresh Lean kernel replays or decimal certificates.

For larger searches, begin with the package's README and reproduction command: check the predicate, exact inputs, state and time bounds, output status, dependencies and resource requirements before running. Some historical programs require external inputs or an original execution environment; see [decimal frontier context](decimal_frontier/README.md). Finite UNSAT, UNKNOWN, resource timeout and an all-parameter proof are distinct outcomes. [Current state](../docs/CURRENT_STATE.md) identifies superseded search families. Identical controls and frozen snapshots are grouped by the duplicate inventory while retaining their provenance.

## Engine release history

Engine release ZIPs and `math_v*.zip` remain immutable. The GPU engine iterates the actual reverse-and-add orbit of 196. Each engine ZIP is a self-contained release with its own README. The offline prefix certificates in `math_v7.zip` are outside the active Lean build and retain their original resource requirements.

| File | What it is |
| --- | --- |
| [196-Engine-Fixed.html](196-Engine-Fixed.html) | browser engine page |
| [lychrel196_v3_cuda_metal_codex.zip](lychrel196_v3_cuda_metal_codex.zip) | engine release |
| [lychrel196_v4_bits.zip](lychrel196_v4_bits.zip) | engine release |
| [lychrel196_v5.zip](lychrel196_v5.zip) | engine release |
| [lychrel196_v5_diag.zip](lychrel196_v5_diag.zip) | engine release |
| [lychrel196_v6.zip](lychrel196_v6.zip) | engine release |
| [lychrel196_v6r.zip](lychrel196_v6r.zip) | engine release |
| [lychrel196_v6r2.zip](lychrel196_v6r2.zip) | engine release |
| [lychrel196_v6r3.zip](lychrel196_v6r3.zip) | engine release |
| [lychrel196_v7.zip](lychrel196_v7.zip) | engine release |
| [math_v7.zip](math_v7.zip) | offline, Lean-verified width-7 and width-8 prefix exclusions (not on main, not built by CI); see the README inside |
| [lychrel196_v7r.zip](lychrel196_v7r.zip) | engine release |
| [lychrel196_v8.zip](lychrel196_v8.zip) | engine release |
| [lychrel196_v8b.zip](lychrel196_v8b.zip) | engine release |
| [lychrel196_v9.zip](lychrel196_v9.zip) | engine release |
| [lychrel196_v10.zip](lychrel196_v10.zip) | engine release (decimal pair sums in the warp windows; the production engine since 2026-10-20) |
| [paper/p196_computation_draft.md](paper/p196_computation_draft.md) | draft note on the engine and the production run (computation only); [paper/data/milestones.csv](paper/data/milestones.csv) has the checkpoint hashes |
| [math_v6.zip](math_v6.zip) | math package |

Computation is evidence about finitely many steps only; it does not prove anything about all times.

The offline verification description in this historical release table refers to the package's original recorded validation. Current active-source verification and archive limitations are documented in [VERIFICATION](../docs/VERIFICATION.md).
