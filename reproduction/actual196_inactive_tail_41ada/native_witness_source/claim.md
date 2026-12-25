## Source-only extension / 41ada — exact inactive-tail native witness transport

This extends the narrowly owned original-DFA inactive-tail normalization in [8051334758](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8051334758). Given the same `ReachableNormal M K`, the new obligation restricts an existing native closure witness to active DFA coordinates:

```text
rcK i a b := a.val < K ∧ b.val < K ∧ rc i a b
xK i letter p b := p.val < K ∧ b.val < K ∧ x i letter p b
rawK a monitor := decide (a.val < K) && raw a monitor
```

The target is preservation of the actual accepted `NativeClosureRows` 和 `checkSafetyRows (booleanOfDFA ...)` predicates after the inactive-row reset, while retaining the original45 native states, INIT convention, every original finish row, 和 all11 center slots. The old witness remains exact on active coordinates. This is a concrete missing constructor obligation; semantic `Closed`/`Safe` equivalence alone is not being promoted to native-CNF satisfiability equivalence.

Dedup read current native APIs at main `dc1f443a22ef1c9d875e7131136ab338e1b3aa53`, the prior2110-comment inventory plus the refreshed final page through2120 records, 和 both sibling owners. Existing `closed_native_closure_witness` 和 `safe_exists_boolean_safety` construct witnesses from the semantic properties; no existing inactive-reset transport of arbitrary native witnesses was located. No overlapping owner was reported.

The underlying new InactiveTail compilation remains UNKNOWN after executor disconnection, with its original source/started record preserved and no observed object or terminal receipt. New witness work is source-only until its dependencies and its own strict gate pass. Frozen original36, completed37/38, all accepted proof modules, original queries 和 controls remain untouched. No solver or new census is part of this scope.
