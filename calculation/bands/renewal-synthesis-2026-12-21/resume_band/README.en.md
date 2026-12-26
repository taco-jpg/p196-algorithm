> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Period-48 rooted-interface continuation

**Result: no complete rooted exterior, physical decimal return, or Lychrel
certificate was found.** This directory preserves new constructive methods,
successful reconstruction controls, exact bounded-search outcomes, and any
finite temporal prefixes recovered during sampling.

The fixed input corpus is in `../t12_attempt`. Its birth fixtures are
reconstructed from repository commit
`9959500fc224934d808725feff52f5175b6bdf1d`; the provenance and checking command
are in `../t12_attempt/birth_fixture_provenance.json` and
`../t12_attempt/rebuild_birth_fixtures.py`.

## Target and change of method

We seek a complete finite exterior `B` for either centre-bearing band
`V=(5,11,8), C=(13,2,13)` or
`V=(13,7,10), C=(5,16,5)`, so that the physical pairword template

```
P(m) = B ++ V^m ++ C ++ reverse(V^m) ++ reverse(B)
Phi^48(P(m)) = P(m+2)
```

holds uniformly for sufficiently large `m`, with clock `(1000)^12`.
The centre pieces already exist in the pinned repository. The missing
exterior must close all 48 temporal phases with the actual carry equations.
An open temporal prefix is not that exterior.

The earlier four monolithic SAT timeouts are not repeated here. The new
search removes each known root prefix from the formula, replaces it with
its exact carry interface, and grows the remaining unknown strip one spatial
column at a time. Learned clauses are retained across widths and terminal
band assumptions. For each width, both base bands, six clock-preserving
temporal origins `tau=0,4,8,12,16,20`, and three spatial origins are queried:
36 target cells per completed width. Added width zero is included.

`interface_extend.py` uses decimal digit variables at every phase.
`interface_extend_v2.py` eliminates those auxiliary variables at
nonoverflow phases using the direct exact table

```
y = (x + low_in) mod 10 + (x + high_in) mod 10.
```

Both explicitly match the previous high digit at every overflow seam.
The v2 formulation uses 1,248 new Boolean variables per 48-phase column,
versus 1,968 in v1. This changes encoding size; it does not relax the target.

`interface_path.cpp` is a separate positive-only method. It enumerates the
exact two-choice temporal transition graph above an interface, counts closed
temporal walks, samples complete columns, and retains a bounded spatial beam.
The optional `--lookahead` rejects states having no exact next closed column
before beam selection. The reachability test uses backward bitset dynamic
programming. Sampling, beam pruning, and visited-state suppression make this
method incomplete. An exhausted beam proves no nonexistence statement.
`run_interface_path.py` prepares exact inputs and independently replays any
returned physical prefix. Its newer snapshot output preserves one retained
finite temporal prefix even when no terminal band closes.

## Completed solver tranche

Every entry below uses period 48, the stated fixed root prefix, the 36 band
targets described above, and 1,000 conflicts per query. `UNKNOWN` means the
conflict budget expired. The per-cell JSONL records retain exact widths,
target coefficients, temporal/spatial origins, status, elapsed time, and CNF
size; they are authoritative for partially completed final widths.

| Case | Fixed prefix width | Encoder | Queries | SAT | Scoped UNSAT | UNKNOWN |
|---|---:|---|---:|---:|---:|---:|
| 69 | 5 | v1 | 2,196 | 0 | 300 | 1,896 |
| 1961 | 21 | v1 | 2,196 | 0 | 284 | 1,912 |
| 3824 | 27 | v2 | 1,347 | 0 | 361 | 986 |
| 9669 | 44 | v2 | 1,279 | 0 | 261 | 1,018 |
| **Total** | | | **7,018** | **0** | **1,206** | **5,812** |

Cases 69 and 1961 completed added widths 0 through 60 in approximately 189
and 193 seconds, within separate 300-second driver budgets. Case 3824
completed widths 0 through 36 and 15 queries at width 37; case 9669 completed
widths 0 through 34 and 19 queries at width 35. These two runs reached their
separate 120-second driver budgets. Each driver checks
wall time between bounded solver calls; the external shell timeout is a
separate backstop. `UNSAT` refers only to its exact finite fixed-prefix cell.
No general exterior exclusion, proof trace, or Lean theorem is claimed.

One additional free-terminal query, case 69 plus 24 unknown columns,
returned `UNKNOWN_CONFLICT_LIMIT` after 20,000 conflicts in approximately
2.25 seconds. It does not impose a band boundary; its scope is narrower in
what it would establish positively, while its constraint set is weaker.

## Positive controls

All controls start with only the first 30 columns of the known B34/W9
twelve-phase exterior. The last four columns are unspecified. Both SAT
encoders prove no exact W9 closure at added widths 0,1,2,3, then synthesize
the four missing columns at width 4. Literal carry replay matches every
published B34 row. The path sampler independently finds the same four-column
extension. These are reconstructions of an existing exterior, not new
decimal witnesses. Control metadata uses `control=true` and no birth-case ID.

The saved outputs are `positive_control.json`, `positive_control_v2.json`,
and `path_positive_control.json`. The latter's inner C++ search took less
than a millisecond in its original run, excluding compilation and Python
startup. `path_positive_control_lookahead.json` additionally checks the
one-column viability filter on the same reconstruction. Controls are
excluded from the 7,018 target-query count.

## Completed interface-path samples

Each sample starts from all six stored birth interfaces. The counts are
generated exact local candidate interfaces before beam retention. They are
not full physical-number returns or exhaustive interface censuses.

| Output | Seed | Beam | Samples per node | Generated | Final depth | Inner runtime |
|---|---:|---:|---:|---:|---:|---:|
| `path_birth48.json` | 1961221 | 500 | 128 | 22,679 | 5 | 0.30 s |
| `path_birth48_lookahead.json` | 1961221 | 1,500 | 1,024 | 5,524,850 | 17 | 79.44 s |
| `path_birth48_checkpoint.json` | 20261221 | 500 | 512 | 575,416 | 9 | 8.99 s |

The last two use exact one-column viability pruning. All three exhausted
their retained beams without a terminal band closure. Because columns and
paths were sampled, that exhaustion is not an UNSAT result.

The checkpoint retains a concrete width-60 temporal prefix: case 14772's
52 known columns plus eight reconstructed columns. Its 48 stored rows have
minimal temporal period 24. Independent literal arithmetic validates every
phase transition with an admissible interior carry. Its interior boundary
is still open, so it is a reusable finite fixture rather than a physical
return or an infinite orbit. Earlier path runs preceded addition of this
snapshot output; their search results remain preserved verbatim.

## Carry-interface lemma

For a valid finite rooted prefix of width `w>=2`, let `x` be its last
coefficient, `z` the preceding coefficient, `a` the known low carry into
the last column, and `y` the next-time last coefficient. Let `b` be the
unknown high carry entering the prefix from its interior. The following
facts follow directly from the decimal carry equations:

* At a nonoverflow phase,
  `y=(x+a)%10+(x+b)%10`. The two choices of `b` give different outputs,
  so the valid high-inlet mask is a singleton. Its bit is
  `b=(y mod 2) XOR a`, with the full decimal equality still required.
* At an overflow phase with `x!=9`, the carry sent from the last column
  towards the root is independent of `b`. The next prefix omits the last
  column's high digit. Therefore both inlet choices give the same rooted
  output, and a valid prefix has high-inlet mask `{0,1}`.
* At an overflow phase with `x=9`, the carry sent towards the root equals
  `b`. The last output is `y=(9+a)%10+(z+b)%10`, so at most one inlet works.

The last two statements use the overflow shift of paired output columns;
omitting that shift would give the wrong boundary. This is an explicit
derivation from the existing carry model, with no historical novelty claim.
It explains why the six stored birth interfaces have free high inlets at
almost every overflow phase, while their nonoverflow inlets are fixed.
It also supports eliminating unnecessary phase digit variables in v2.

## Reproduction

Requirements: Python 3, `python-sat` with `cadical195`, and a C++17 compiler.
Keep this directory beside `t12_attempt` so the checked fixtures and pinned
`bandsat.py` dependency resolve. Wall times depend on the host.

```sh
python3 interface_extend.py --control --max-width 4 --conflicts 10000 --seconds 60 --output positive_control.json
python3 interface_extend_v2.py --control --max-width 4 --conflicts 10000 --seconds 60 --output positive_control_v2.json
python3 run_interface_path.py --control --beam 300 --depth 12 --per-node 512 --seconds 30 --output path_positive_control.json

timeout 330 python3 interface_extend.py --case 69 --max-width 60 --conflicts 1000 --seconds 300 --all-phases --output case69.json
timeout 330 python3 interface_extend.py --case 1961 --max-width 60 --conflicts 1000 --seconds 300 --all-phases --output case1961.json
timeout 130 python3 interface_extend_v2.py --case 3824 --max-width 60 --conflicts 1000 --seconds 120 --all-phases --output case3824_v2.json
timeout 130 python3 interface_extend_v2.py --case 9669 --max-width 60 --conflicts 1000 --seconds 120 --all-phases --output case9669_v2.json

python3 free_terminal.py --case 69 --width 24 --conflicts 20000 --output free_terminal_case69_w24.json
python3 run_interface_path.py --beam 500 --depth 120 --per-node 128 --seconds 90 --output path_birth48.json
python3 run_interface_path.py --beam 1500 --depth 120 --per-node 1024 --seconds 90 --lookahead --output path_birth48_lookahead.json
python3 run_interface_path.py --beam 500 --depth 120 --per-node 512 --seconds 30 --seed 20261221 --lookahead --output path_birth48_checkpoint.json
```

`completed_runs.json` records the finished outcomes, controls, exact query
counts, budgets, and retained artifacts. `verify_continuation.py` validates
the saved controls and finite-prefix snapshots using independent literal
carry arithmetic. Console copies, compiled binaries, and Python caches are
incidental and may be omitted from publication.

The remaining obligation is still an exact complete-number return with
uniform pumping and palindrome avoidance. Finite prefixes, centre pieces,
low interface scores, time limits, and conflict limits do not discharge it.
