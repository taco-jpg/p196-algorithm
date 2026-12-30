# Constructive rooted-exterior search, December 21, 2026

**Outcome: UNDECIDED. No complete decimal witness was obtained.**

Repository source: `taco-jpg/p196-algorithm`, immutable commit
`9959500fc224934d808725feff52f5175b6bdf1d`.

## Exact positive target

For the ordinary decimal reverse-and-add pairword map `Phi`, seek a finite
rooted exterior `B` such that the whole palindromic coefficient template

`P(m) = B ++ V^m ++ C ++ reverse(V^m) ++ reverse(B)`

satisfies `Phi^48(P(m)) = P(m+2)` uniformly for all sufficiently large `m`.
The target clock is `(1000)^12`. Two stored centre-bearing choices were used:

| V | C |
|---|---|
| (5,11,8) | (13,2,13) |
| (13,7,10) | (5,16,5) |

The repository supplies the 24-step growing-centre pieces. Repeating those
pieces twice gives the 48-step target. Every background phase of either band
contains an odd coefficient, which would provide palindrome avoidance once
a complete physical return is supplied.

The missing object is the complete rooted exterior `B` with compatible
physical carries. A centre return or an admissible root prefix alone does
not supply it.

## Source reconciliation that changed the search

`results/obstructions/tstar-renewal/all-multiples-template-return.md` supersedes the older open T12 target in
`docs/history/boundaries/rooted-w9-u3/regeneration-checkpoint-2026-10-29.md`. Its report, `round12/t12_all_m/FINAL.md`, includes an
erosion theorem excluding the fixed-q T12 return at all periods in its
separated-band regime. Corollary A3 also forces depletion of the inner band
in nondecreasing-q standard-clock returns in that regime.

`results/automata/history-towers/period16-period55-reductions.md` reports that every rooted closed 24-history
of clock `(0001)^6` is 12-periodic. Its ICH definition explicitly includes
arbitrary periodic coefficient lattices. Rotating the clock gives the same
conclusion for `(1000)^6`. Since both target bands have minimal temporal
period 24, this existing result prevents a 24-period rooted exterior from
emitting either band, at every width. This is a deduction from that existing
COMPUTED input, rather than a fresh replay of its large birth census.
It motivated the constructive period-48 search.

## Preserved implementation

- `strict_root.py`: exact SAT synthesis of a rooted periodic exterior with
  the band boundary fixed at every phase. Root carry, top overflow, band
  carry, temporal return, coefficient range, and the overflow seam digit are
  constrained. Any SAT model receives an independent literal carry replay
  at all phases with both far-end carry choices. `bandsat.py` is the pinned
  repository encoder dependency.
- `recover_birth_heads.cpp`: reconstructs the six open period-48 birth
  interfaces' concrete 12-period rooted prefixes from the original interface
  BFS. The BFS gives 22,657 interfaces and saturation level 70, matching the
  repository. `birth_heads.json` preserves the resulting shortest heads.
- `birth_prefixes.json`: these heads followed by their stored first
  non-12-periodic column, rotated to clock `1000`. Cases 69, 1961, 3824, 9669,
  12874, 14772 have widths 5, 21, 27, 44, 49, 52 respectively.
- `rebuild_birth_fixtures.py`: reproducibly rebuilds both fixtures from the
  pinned repository's C++ interface enumeration and the exact published birth
  columns. `--check` confirms equality with both stored JSON fixtures.
  `birth_fixture_provenance.json` records the source commit, log paths,
  line numbers, literal birth records, and the temporal rotation.
- `verify_birth_prefixes.py`: independent forward arithmetic validation of
  all 288 phase transitions, with an unspecified high carry chosen from
  `{0,1}`. Every case passes. Scope: finite rooted temporal prefixes.
- `interface_beam.py`: a bounded positive-only heuristic over exact periodic
  carry interfaces. No candidate was found; its failed search has no
  exclusion consequence.

## Meaningful controls

The strict encoder, given the known B34 source exterior for W9, returned SAT
in approximately 0.62 seconds. Independent literal carry replay matched
all twelve published rows with both possible far-end carries.
The full model is retained in `control_w9.json`.

The existing independent centre replay returned `EQUAL` for each target at
`N=48, j=2, m=20`, with source window length 123 and target length 135.
This validates the exact centre inputs to the constructive search.

```sh
python3 verify_birth_prefixes.py
python3 rebuild_birth_fixtures.py --repo ../../.. --check
python3 centre_replay.py --V 5,11,8 --C 13,2,13 --N 48 --j 2 --m 20
python3 centre_replay.py --V 13,7,10 --C 5,16,5 --N 48 --j 2 --m 20
```

## Candidate searches and exact budgets

The primary targets use the open birth case 14772, whose physical rooted
prefix has width 52, and synthesize the remaining exterior up to width 88.
Each instance has 174,976 variables and 2,035,153 clauses.

```sh
timeout 240 python3 strict_root.py --V 5,11,8 --w 88 --N 48 --solver cadical195 --prefix birth_prefixes.json --case 14772 --output strict_case14772_V5_11_8_w88_N48.json
timeout 240 python3 strict_root.py --V 13,7,10 --w 88 --N 48 --solver kissat404 --prefix birth_prefixes.json --case 14772 --output strict_case14772_V13_7_10_w88_N48.json
```

Two earlier width-40 targets leave the entire exterior unspecified; each
contains 79,600 variables and 923,569 clauses.

```sh
timeout 420 python3 strict_root.py --V 5,11,8 --w 40 --N 48 --solver cadical195 --output strict_5_11_8_w40_N48.json
timeout 420 python3 strict_root.py --V 13,7,10 --w 40 --N 48 --solver kissat404 --output strict_13_7_10_w40_N48.json
```

All four target runs terminated with shell exit code 124 at their explicit
time limits: **UNKNOWN_TIME_LIMIT**, with no SAT model and no UNSAT result.
Exact terminal statuses are recorded in `run_status.json`. No theorem of
nonexistence follows from a time limit or from the
bounded heuristic. No Lean theorem or completed decimal certificate is
claimed. The original computations made no public repository change; this publication preserves their source and terminal statuses.
