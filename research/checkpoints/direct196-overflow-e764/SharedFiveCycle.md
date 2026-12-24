# Remaining width-five abstract cycles

## Status

Lean draft pending the parent-owned canonical gate. The witness is a cycle of
the finite-prefix inverse abstraction. It does not assert an actual decimal
orbit, a compatible global inlet stream, a palindrome, or a196 verdict.

- Source: `lean/P196/Direct196Overflow/SharedFiveCycle.lean`.
- Exact source blob: `9a017deb117a957a6f4d6ca32eede808b4b64db8`.
- Namespace: `Direct196Overflow.SharedFiveCycle`.
- Endpoints: `entries_checked`, `cycle_checked`, `long_paths`.
- Reused imports: `Agent117RemainingCycles.PrefixCycle` and
  `Agent104P620Witness.LongRowsBase`.

## Fixed saved witnesses

| Target | Backward entry length | Common cycle length |
|---|---:|---:|
| [11,0,11,0,0] |121|48|
| [11,0,11,0,11] |121|48|
| [11,11,0,0,0] |144|48|
| [11,11,0,0,11] |144|48|

The common cycle is based at [2,10,14,11,0]. The first two witnesses are read
unchanged from the preserved root fifth-column probe. The other two originally
enter [2,11,1,2,1] after130 edges. That is the same48-cycle with a different
starting point; appending14 already saved cycle edges reaches the chosen
common base point, producing144-edge entries.

No new predecessor closure is computed by this extraction. The exact four
paths and shared cycle contain578 labelled edges when read separately.
Sharing repeated suffixes leaves332 stored segment edges; every emitted
coefficient and inlet is independently checked by the existing Lean
`walkOK`/forward-prefix semantics.

The entry paths for the first pair join after11 edges; those for the second
pair join after8. An initial extraction assumed both pairs joined after8;
its assertion failed before a new output was written. The corrected extractor
derives the common-suffix cut from the saved paths. This was a data factoring
repair, not a change to the paths or mathematical relation.

## Exact semantic scope

The public `long_paths` theorem produces
`BackPath (LongEdge 5)` for each entry and for the48-edge cycle. It uses
the accepted inverse equivalence and `LongCompatible.length_eq`, so the
result retains width5 throughout. It does not silently substitute closure
under an unrestricted-width inverse for the actual `longPred 5` relation.

The existing cycle-power and rank-bound theorems apply directly to these paths.
Their generic proofs are not duplicated in this module. The obstruction is to
a complete strict-rank certificate using this abstraction. Additional actual
source information may still exclude these rows; the witnesses do not supply
an actual196 realization.

## Reproduction

```sh
python research/checkpoints/direct196-overflow-e764/extract_shared_five_cycle.py --root-data research/checkpoints/direct196-overflow-e764/four_fifth_column_branches.json.gz --sibling-data research/checkpoints/direct196-overflow-e764/prefix11000_fifth_probe.json.gz
```

Both plain JSON and gzip inputs are accepted. The script reuses
`extract_shared_four_cycle.py` for the forward-prefix evaluator and packing
format; no old inverse probes are run by importing that guarded helper.
Output defaults to `shared_five_cycle_witness.json` beside the script.
Only fixed saved edges are evaluated. The Lean source separately checks their
complete forward equations with ordinary kernel reduction.

The positive128-row fifth-column exclusion remains a separate module and is
not inferred from these cycle data. No sixth-column roots were investigated.
