# U5 five-cut search support 和 exact research records

This directory supplies portable search scripts, immutable historical sources,
和 exact computational records. It does not prove or
disprove the decimal Lychrel conjecture. All completed constructive searches
recorded here remain unresolved. Two raw Spacer records report `unsat`, but
their exported model path failed original-rule checks; those records are
explicitly classified as rejected evidence in `search_records/index.json`.

## Mathematical interface already checked in Lean

These scripts use the published `P196.U5Interface.Basic` table 和
`P196.U5Interface.Cuts` finite cut/padding theorems. The exact decimal column
semantics are in `P196.DecimalColumnEncoding.Basic` 和
`P196.DecimalColumnEncoding.Reachability`; the known root control 和 rejected
model clause have separate checked modules in the same namespace.

For the existing 124-phase U5 table, five spatial interfaces are available.
One shared selector chooses a single cut j for every temporal phase. The
exterior coefficient equations, positive leading column, true overflow bits,
和 all 16 required nongrowth guards are unchanged. A candidate at cut j>0
is padded by the actual columns `bulk[j:]`; cut zero requires no padding.
The 620 finite column transitions 和 the conditional padding statement
have compiled Lean proofs. They do not assert that a rooted exterior exists.

A successful search is checked at its selected interface, padded back to
the original target, then checked by ordinary integer arithmetic again.
Only then does the existing `extract_u5.py` emitter generate a complete
`MultiCounterJunction` cycle theorem. That source must compile in Lean before
any infinite-orbit or Lychrel conclusion is accepted.

## Published layout

The runnable scripts are beside this document in
`calculation/new_structures/U5Interface`. The existing `README.md` documents
the original Lean table certificate 和 full-candidate extraction gate.

`search_records/` contains exact historical outcomes, their classification
index, dependency versions, 和 provenance. `search_records/frozen_sources/`
preserves the original source bytes, including historical absolute paths.
`search_records/manifest.json` identifies each published record or runnable
source by its repository path 和 SHA-256. Generated binary caches are omitted;
the preparation command reuses supplied caches before computing missing data.

## Reproduce the data preparation without repeating known graph work

Work in
`calculation/new_structures/U5Interface`. `prepare_multicut_distances.py`
checks for existing tables before doing any graph calculation. Supply every
relevant cache through repeated `--reuse-dir` options. The `--reuse-only`
option fails if anything is missing 和 never invokes a graph tool.

```bash
python3 prepare_multicut_distances.py --data-dir window_data --reuse-dir /path/to/existing/cache --reuse-only
```

For a fresh checkout without cached tables, omit `--reuse-only`; the script
compiles the existing window recurrence 和 generates only missing files.
It produces 14 forward clock-word sets 和 522 distinct target-distance
tables for the five cuts. In this session, 121 target tables were reused 和
401 missing target tables were generated; no earlier target-distance BFS was
repeated. The portable cache check subsequently reused all 522 tables 和
all 14 forward sets, generating none.

The five targets at each temporal window lie on one five-column cycle. The
preparation asserts that their unrestricted co-reachability masks coincide.
The strengthened search uses the pointwise minimum of their distances,
requiring `min_j distance_to_cut_j <= remaining_columns` at every four-phase
window 和 every internal physical cut. The actual endpoint equations still
share one global selector. The union filter is a necessary relaxation, not
a complete physical certificate.

## Search 和 retain the live solver

Use the prepared data directory through `P196_U5_DATA`:

```bash
P196_U5_DATA=/absolute/path/to/window_data python3 u5_multicut_sat.py --width 32 --seconds 600 --solver cadical195 --windows 4 --pause --out u5_union.json
```

The driver uses bounded conflict batches because the installed CaDiCaL195
Python interface does not support its interrupt method. These batches all
resume the same solver 和 retain learned clauses. The reported elapsed time
is exact; a final batch can slightly exceed the requested wall-time budget.

With `--pause`, UNKNOWN writes a record 和 leaves the process holding its
live solver. The default control file is `u5_union.control.json`. Write
control messages through a temporary file 和 atomic rename so the polling
loop cannot consume a partial JSON document:

```python
import json
from pathlib import Path

control = Path('u5_union.control.json')
temporary = control.with_suffix('.tmp')
temporary.write_text(json.dumps({'action': 'resume', 'seconds': 600, 'windows': 4}))
temporary.replace(control)
```

A paused run that began with `--windows 0` can be strengthened to window 4
through the same control message. The driver adds those constraints once
without recreating the solver. A 4-to-0 weakening is rejected. To deliberately
close a paused solver, atomically write `{"action":"stop"}` instead.

Do not start a second identical process merely to obtain another time budget.
The running strengthened query is intentionally retained after UNKNOWN so
its learned clauses can be used for the next concrete step.

## Recorded scope 和 outcomes

The unfiltered five-cut width-32 query ended UNKNOWN after 601.094 seconds,
with 160,337 variables, 1,854,279 clauses, 和 2,860,903 conflicts. Its global
cut choice corresponds to a padded original-target width between 32 和 36.
This result proves neither the existence nor absence of an exterior.

The strengthened width-32 query adds the union-distance constraints. Its
build has 1,987,363 variables 和 8,766,730 clauses. It is a single materially
strengthened cell, not a relabeling of the earlier timeout. Its first budget ended
UNKNOWN after 603.259987 seconds, with 925,301 conflicts. The exact snapshot
is `search_records/u5_multicut_union_w32.epoch0.json`. The live solver was
retained for continuation with its learned clauses; that memory is not
serialized in the record 和 cannot be reconstructed from its JSON alone.
Further epochs, if completed, require separate exact records.

The period-72 scalar-nine 和 period-124 guarded PDR records are retained to
prevent repeating known inconclusive work. The period-72 original exported
interpretation failed a valid first-column control. Both no-transform PDR
paths also failed independent checks of their validation obligations. No
unbounded-width exclusion follows from any of those records.

Historical scope labels 和 original `status` fields are preserved byte for
byte. The classification index 和 the published Lean rejection diagnostic
explain why solver output is not being promoted to a theorem.

## Lean projection for window filters

`P196.DecimalColumnEncoding.TemporalWindow` proves projection from exact cyclic
columns to open temporal windows, forward reachability preservation, 和 the
indexed remaining-column necessity for a union of targets. The concrete BFS
arrays 和 BDD clauses have independent computational audits; they are not
asserted as separately kernel-verified tables. Every proposed integer still
requires the complete existing Lean cycle theorem.
