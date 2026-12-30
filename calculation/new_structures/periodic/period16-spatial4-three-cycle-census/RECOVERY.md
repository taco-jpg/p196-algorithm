# U32 source recovery and verification scope

The repository organization audit on 2026-12-23 found that the original
`verify_p16_m4_48cycle.py` could not be parsed: the `continue` inside the
functional-graph enumeration was over-indented, and the file ended in
non-UTF-8 bytes after the complete `tonum_lsd` function. Git history contains
only the already-damaged version of this file.

## Preservation

- [Exact original bytes](history/verify_p16_m4_48cycle.py.original.bin), SHA-256
  `81607bf7ad72b7acbe0b1f08f3dea2560db58547868c34a8f8dd19fa14fa4fb2`.
- [Original introduction](https://github.com/taco-jpg/p196-algorithm/blob/53af1d862dbd46dc9d0b0985eab2303881e07b70/calculation/new_structures/U32/verify_p16_m4_48cycle.py).
- Original notes, mathematical claims, and [published CSV](cycle_data.csv)
  are preserved. Their historical reports of successful runs are not new
  verification evidence.

## Working entry point

```sh
python3 calculation/new_structures/periodic/period16-spatial4-three-cycle-census/verify_p16_m4_48cycle.py
```

The published recovery driver has been extended into one implementation using
its surviving mathematical helpers. New independent carry comparisons, local
equation checks and fixed-point lift controls supplement the recovered finite
census and CSV checks. This is newly written verification code, not a claim that
the missing historical tail was recovered. Python's standard library suffices.
The driver rejects `python -O`, exits nonzero on failed checks, writes progress
to standard error, and emits JSON to standard output.

The [completed execution receipt](reproduction_receipt.json) records its exact
source, original damaged-source and unchanged historical CSV hashes. The run
reproduces the following finite results without changing historical numbers.

## Reproduced checks

| Check | Observed result |
| --- | --- |
| Complete four-cell row space | 130,321 starting rows |
| Independent carry-map comparisons | 260,640: every non-neutral row, both overflow bits |
| Prescribed 16-step map | 128,126 complete; 2,195 encounter the neutral row |
| Functional-graph cycles | 110: 60 fixed points and 50 three-cycles |
| Primitive reflected components | 48 fixed points; 16 three-cycles |
| Historical CSV cycles | All 16 matched, including directed successor order |
| Target cuts | All 64 checked; eight cycles of charge 3 and eight of charge 6 modulo 9 |
| Local column/phase equations | 3,072 instances checked |
| Fixed-point 48-phase lifts | All 48 have zero charge on every cut |
| Canonical-root charge | 0 |

The bounds remain base 10, spatial period 4, epoch length 16, and clock `(01)^8`.
Three-cycles are lifted to 48 phases; this does not assert minimal period 48.
The historical helper tries both initial carry bits. A new independent solver
starts at a non-9 coefficient, which forces an outgoing carry, and propagates
around the ring in both directions. Their outputs and carry arrays agree over
the complete stated domain. The retained exhaustive graph routine is reused.

The reproduced CSV fields are `row0`, `row1`, `row2`, `Q_mod9`, and `Q_all_cuts`.
Execution does not rewrite its source or [cycle_data.csv](cycle_data.csv).
These are **COMPUTED** checks. The general charge lemma remains the paper
argument in [IDEAS.md](IDEAS.md); no Lean formalization or new proof of that
general lemma is supplied. No decimal Lychrel witness, general-clock exclusion,
or exclusion of periods divisible by 144 follows from this driver.

## Historical bigint controls remain unreproduced

The reports describe 64 real-bigint controls, for 16 cycles and
`q=20,40,80,160`, but the retained U32 material does not specify:

- The initial decimal digits, digit-splitting rule, and seed construction.
- Band alignment, end padding, and boundary conventions.
- The interior extraction and removal of boundary effects over 48 steps.
- Which `q` corresponds to the single recorded overflow stream per cycle.

Accordingly, `q20_digits`, `q40_digits`, `q80_digits`, `q160_digits`,
`measured_overflow_48steps`, and `matches_target_g` were not regenerated or
changed. The receipt explicitly labels those controls `not_reproduced`.
No substitute seed construction was invented.

The original report bodies in [IDEAS.md](IDEAS.md), [NOTES.md](NOTES.md), and
[TARGET.md](TARGET.md) remain below updated status banners. The historical command now invokes the single bounded driver above.
