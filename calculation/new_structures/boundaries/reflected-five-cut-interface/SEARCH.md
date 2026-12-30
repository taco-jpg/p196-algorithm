# U5 five-cut search support and exact research records

This directory supplies portable search scripts, immutable historical sources,
and exact computational records. It does not prove or
disprove the decimal Lychrel conjecture. All completed constructive searches
recorded here remain unresolved. Two raw Spacer records report `unsat`, but
their exported model path failed original-rule checks; those records are
explicitly classified as rejected evidence in `search_records/index.json`.

## Mathematical interface already checked in Lean

These scripts use the published `P196.PeriodicBulkInterfaces.FiveCut124.Basic` table and
`P196.PeriodicBulkInterfaces.FiveCut124.Cuts` finite cut/padding theorems. The exact decimal column
semantics are in `P196.DecimalColumnEncoding.Basic` and
`P196.DecimalColumnEncoding.Reachability`; the known root control and rejected
model clause have separate checked modules in the same namespace.

For the existing 124-phase U5 table, five spatial interfaces are available.
One shared selector chooses a single cut j for every temporal phase. The
exterior coefficient equations, positive leading column, true overflow bits,
and all 16 required nongrowth guards are unchanged. A candidate at cut j>0
is padded by the actual columns `bulk[j:]`; cut zero requires no padding.
The 620 finite column transitions and the conditional padding statement
have compiled Lean proofs. They do not assert that a rooted exterior exists.

A successful search is checked at its selected interface, padded back to
the original target, then checked by ordinary integer arithmetic again.
Only then does the existing `extract_u5.py` emitter generate a complete
`MultiCounterJunction` cycle theorem. That source must compile in Lean before
any infinite-orbit or Lychrel conclusion is accepted.

## Published layout

The runnable scripts are beside this document in
`calculation/new_structures/boundaries/reflected-five-cut-interface`. The existing `README.md` documents
the original Lean table certificate and full-candidate extraction gate.

`search_records/` contains exact historical outcomes, their classification
index, dependency versions, and provenance. `search_records/frozen_sources/`
preserves the original source bytes, including historical absolute paths.
`search_records/manifest.json` identifies each published record or runnable
source by its repository path and SHA-256. Generated binary caches are omitted;
the preparation command reuses supplied caches before computing missing data.

## Reproduce the data preparation without repeating known graph work

Work in
`calculation/new_structures/boundaries/reflected-five-cut-interface`. `prepare_multicut_distances.py`
checks for existing tables before doing any graph calculation. Supply every
relevant cache through repeated `--reuse-dir` options. The `--reuse-only`
option fails if anything is missing and never invokes a graph tool.

```bash
python3 prepare_multicut_distances.py --data-dir window_data --reuse-dir /path/to/existing/cache --reuse-only
```

For a fresh checkout without cached tables, omit `--reuse-only`; the script
compiles the existing window recurrence and generates only missing files.
It produces 14 forward clock-word sets and 522 distinct target-distance
tables for the five cuts. In this session, 121 target tables were reused and
401 missing target tables were generated; no earlier target-distance BFS was
repeated. The portable cache check subsequently reused all 522 tables and
all 14 forward sets, generating none.

The five targets at each temporal window lie on one five-column cycle. The
preparation asserts that their unrestricted co-reachability masks coincide.
The strengthened search uses the pointwise minimum of their distances,
requiring `min_j distance_to_cut_j <= remaining_columns` at every four-phase
window and every internal physical cut. The actual endpoint equations still
share one global selector. The union filter is a necessary relaxation, not
a complete physical certificate.

## Search and retain the live solver

Use the prepared data directory through `P196_U5_DATA`:

```bash
P196_U5_DATA=/absolute/path/to/window_data python3 u5_multicut_sat.py --width 32 --seconds 600 --solver cadical195 --windows 4 --pause --out u5_union.json
```

The driver uses bounded conflict batches because the installed CaDiCaL195
Python interface does not support its interrupt method. These batches all
resume the same solver and retain learned clauses. The reported elapsed time
is exact; a final batch can slightly exceed the requested wall-time budget.

With `--pause`, UNKNOWN writes a record and leaves the process holding its
live solver. The default control file is `u5_union.control.json`. Write
control messages through a temporary file and atomic rename so the polling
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
A process that survives its budget can retain learned clauses for continuation.
A saved JSON outcome alone does not retain those clauses.

## Recorded scope and outcomes

The unfiltered five-cut width-32 query ended UNKNOWN after 601.094 seconds,
with 160,337 variables, 1,854,279 clauses, and 2,860,903 conflicts. Its global
cut choice corresponds to a padded original-target width between 32 and 36.
This result proves neither the existence nor absence of an exterior.

The strengthened width-32 query adds the union-distance constraints. Its
build has 1,987,363 variables and 8,766,730 clauses. It is a single materially
strengthened cell, not a relabeling of the earlier timeout. Its first budget ended
UNKNOWN after 603.259987 seconds, with 925,301 conflicts. The exact snapshot
is `search_records/u5_multicut_union_w32.epoch0.json`. The live solver was
resumed with its learned clauses, then terminated unexpectedly with exit code
137 before producing a second-epoch result. The termination record is separate
and its cause is unestablished. Learned memory was lost; it is not serialized in
JSON. No query was restarted merely to recreate the same time budget.

The period-72 scalar-nine and period-124 guarded PDR records are retained to
prevent repeating known inconclusive work. The period-72 original exported
interpretation failed a valid first-column control. Both no-transform PDR
paths also failed independent checks of their validation obligations. No
unbounded-width exclusion follows from any of those records.

Historical scope labels and original `status` fields are preserved byte for
byte. The classification index and the published Lean rejection diagnostic
explain why solver output is not being promoted to a theorem.

## Lean projection for window filters

`P196.DecimalColumnEncoding.TemporalWindow` proves projection from exact cyclic
columns to open temporal windows, forward reachability preservation, and the
indexed remaining-column necessity for a union of targets. The concrete BFS
arrays and BDD clauses have independent computational audits; they are not
asserted as separately kernel-verified tables. Every proposed integer still
requires the complete existing Lean cycle theorem.

## Conditioned suffix continuation

After the union process was lost, a materially different encoding was prepared
from the same existing tables. It retains the exact base equations and global
cut selector, omits the broad all-width union layer, and adds target-specific
four-phase distance constraints only at the final three internal cuts.
At remaining depth `r`, the condition is `selector[j] -> distance(state,I_j)<=r`.
Only the BDD root is conditional; its internal mux equations remain unconditional.

```bash
P196_U5_DATA=/absolute/path/to/window_data python3 u5_multicut_sat.py --width 32 --seconds 600 --solver cadical195 --windows 0 --suffix 1,2,3 --pause --out u5_suffix.json
```

This is a documented existing research cell; inspect its exact records before
starting any additional process. The actual initial build has 546,363 variables
and 3,251,195 clauses, versus 1,987,363 and 8,766,730 in the earlier union encoding.
It strengthens selected-endpoint propagation while removing redundant middle-cut
filters. Both encodings retain the same exact base model set; runtime improvement
is not guaranteed. No new BFS was used for this construction.

The driver records process memory and CPU telemetry. Atomic resume controls can
append previously uninstalled suffix depths while retaining the same solver.
They can also install the specifically named `phase0_mod11` transport. Its
current version is the explicit `u5_verified_constraints_v1` bundle: the original
modular encoder plus the proved second-column domain clauses. Both components
have Lean endpoints, official verification receipts, and independent controls.
The bundle is not installed automatically at startup.
The following control preserves `windows=0`, retains the existing suffix depths,
and installs the explicitly versioned verified-constraints bundle:

```python
command = {'action': 'resume', 'seconds': 600, 'extensions': ['phase0_mod11']}
```

Write that object to the paused process's control file through a temporary file
and atomic rename as above. The driver records the installed extension's exact
source hash and added clauses. Removing installed constraints is unsupported.

The modular filter applies only to the exact checksummed width-32 U5 target.
A cumulative residue automaton sums the phase-zero coefficients with alternating
signs; the final state is gated by the existing selector. Required residues at
cuts 0..4 are `[9,7,7,9,1]`, proved in `U5Mod11.physical_prefix_phase_zero`.
This is an application of existing charge machinery. It asserts no full exterior.

`search_records/audits/` preserves the independent audit receipt and the isolated
control scripts. Their original workspace paths are historical provenance; the
runnable search modules are installed beside this document. The audit receipt
predates the official gate; `root_residue_verification.json` records its later
success. No isolated control is presented as a solution of the full query.

## Certified second-column continuation

The suffix-only first budget ended UNKNOWN at 604.915987891 seconds, with
2,341,011 conflicts, 7,681,953 decisions, and 1,891,437,788 propagations. Its exact
immutable snapshot is `search_records/u5_multicut_suffix_w32.epoch0.json`.
The process remained paused with its solver state while the F2 proof passed.

The second-column result is now formalized in `P196.PeriodicBulkInterfaces.FiveCut124.SecondColumn`.
The exact initial coefficient set is `{1,2,3}`, with all 124 phase domains proved
necessary from two actual ColumnSteps. Three concrete width-2 witnesses prove
that all three initial values occur at this limited prefix level. They do not
supply a connection to the periodic bulk or a complete integer orbit.

The same live solver subsequently installed the transparent bundle and resumed
for another 600-second budget. It added 352 variables and 10,269 clauses:
8,277 modular clauses plus 1,992 F2 domain units. The resulting counters are
546,715 variables and 3,261,464 clauses. No solver restart or live loader change
was used. Exact control/events and frozen bundle sources are archived separately.
A completed second-budget outcome is not inferred from those start records.

`phase0_mod11_filter.standalone.py` preserves the original encoder. The current
wrapper names both components, both proof endpoints, their source/data hashes,
and separate clause counts. `second_column_filter.py` verifies the exact F2 data
hash before adding units. The original `u5_f2_dp.json` status label predates the
proof; its bytes are preserved, with the completed Lean receipt stored separately.

The frozen driver installs each transport name only once. Future F3 clauses are
not silently injected through that already-consumed name. Any later modification
must preserve an explicit, reviewable relation between the live query and its records.
# Certified bounded-width result and retained search status

`P196.PeriodicBulkInterfaces.FiveCut124.WidthSix` now proves that no positive rooted exterior of
width 1 through 6 reaches any of the five cuts under the supplied 124-phase
clock. Its seven-step physical check uses no exterior safety guard. The
width-six SAT verdict remains an original solver record; the independent
Lean proof supplies the exclusion. The raw extraction JSON retains its
earlier guarded horizons, while the Lean predicate and independent audits
establish the guard-free common horizon of seven.

The same width-32 solver subsequently completed epoch 2 with `UNKNOWN`
after 605.204 seconds, for 1,813.489 total solving seconds. Its formula was
unchanged from epoch 1, and it is paused with learned clauses retained.
Exact epoch-2 result, control, events, and archive records are under
`search_records/`. No complete exterior or conjecture resolution was found.

## Earlier third-column certificate and epoch-1 record

The separate `u5_f3_graph.py` calculation consumes the existing first stream
and second-column domains without repeating either computation. Its unchanged
output is `u5_f3_graph.json`; the command and independent audit records are
under `search_records/`. `P196.PeriodicBulkInterfaces.FiveCut124.ThirdColumn` certifies the necessary
three-column core and the exact width-three incompatibility with all five cuts.
The Lean proof uses a common phase-80 port obstruction, with no safety-guard
premise. This supplies no exclusion at any greater width.

The retained width-32 solver's epoch 1 returned `UNKNOWN` after 603.369 seconds,
following epoch 0's 604.916 seconds. The same solver retained its learned
clauses while adding the previously verified modulo-11/F2 bundle. Its current
formula has 546,715 variables and 3,261,464 clauses. The immutable epoch-1 record
is `search_records/u5_multicut_suffix_w32.epoch1.json`, SHA-256
`01573cade346237c63299b433b651b7b861da8a26a69ed0fe91c034d85237b26`.
The adjacent archive record states the exact live-session pause status at
capture. Learned memory itself is not serialized by the JSON record.
Neither epoch supplies a complete exterior or a mathematical exclusion.

