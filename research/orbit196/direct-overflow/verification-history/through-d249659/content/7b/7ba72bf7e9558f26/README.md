# Existing FwdW3 coverage: exact source recovery

The reusable actual-orbit API is `Direct196Overflow.ForwardPrefix.late_prefix_mem`, in original source `184ab69243849aff1ccc1cf83d5f2e69abb19f5d`. Its complete type is:

```lean
theorem late_prefix_mem (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) :
    3 ≤ L ∧
      Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)
```

The only inputs are a canonical representation of the actual orbit 和 `100 ≤ t`. Width at least3 is a conclusion. No palindrome, overflow, structured fourth column, or extra width premise is present.

## Existing proof chain

`Agent124.Forward.invariant` is the generic theorem with explicit closure 和 initial-membership hypotheses. Existing concrete `Agent124.FwdW3.closed` 和 `Agent124.FwdW3.init` discharge those hypotheses for the original tree. The existing `orbit196_100` 和 `canonical100` supply the time100 anchor; `canonical_unique` transfers it to the caller's exact actual row. The source recovery preserves these complete sources. It neither recomputes the closure nor reruns any accepted proof.

The original static lookup report `3f4c38981f041e6fbcee785d4cc661a55421d501` reports all eight requested heads absent:

`[11,14,2]`, `[11,14,11]`, `[5,17,0]`, `[5,17,5]`, `[2,18,10]`, `[2,18,12]`, `[1,9,5]`, `[1,9,6]`.

Given their exact Lean lookup-equality facts, the recovered API contradicts any such actual prefix when `100 ≤ t`. This packet copies the original static report; it does not claim newly checked Lean lookup facts, an all-time exclusion, or a new native acceptance.

## Original acceptance provenance

The separate bounded provenance packet `49bc433243f7a49caf2f4bbefacc620e8439f49a` verified105 exact metadata joins, with zero failures, over the26-source accepted closure. Source/object/import identities agree across base140, original84, original120, 和 the original26 closure. All per-module stored kernel keys are retained.

ForwardPrefix is bound to `original_Gate12_official_report`, SHA256 `1626ebe3911ec0ef2a2b30b351a4b8dc36375372e73b77d3c05214ffec7af840`. Its25 ancestors are bound to `original_history_native_ledger`, SHA256 `1feed6a28374b6bfcf0e52b92ce072c48f0290d8803d4badb061170e93caf7f7`.

These are exact inherited acceptance bindings. The raw original report bodies were not obtained; the recorded ancestor-contract path returned404 once. This recovery does not invent original action counts, timings, logs, or a fourth gate. Runtime 和 resource values remain qualified inherited metadata. No object was fetched, decoded, read, rebuilt, or replayed.

## Early-time scope

The existing `Lychrel196.no_palindrome_through_100` proves only `¬ Palindrome (orbit 196 k)` for `k ≤ 100`. It does not list every early pair-prefix.

The existing all-time `Agent124.FwdW3.no_196_outside_fset` concerns `PalStartsL` 和 retains `noOverflowPre`; its early branch uses that palindrome theorem. Likewise, `ForwardPrefix.overflowing_palindrome_prefix` retains the actual overflow 和 successor-palindrome assumptions. Neither is general all-time actual-prefix coverage.

The retained Fin100 source for12133/121312 checks only those two different heads. It is preserved as a source-only snapshot, without inferring acceptance from a later interrupted cohort. Bounded strict repository searches found only a small-number preimage enumeration, an axiom-audit reference, 和 EightFamilies' early palindrome-family/width facts. Those complete candidate sources are included. Search scope is explicitly limited to the returned indexed repository snapshot; no claim is made about every detached historical archive.

Consequently, this recovery does not establish the eight requested exclusions for `t < 100`. It also does not assert any early occurrence.

## Verification 和 custody

The reproducible read-only checker passed74 identity/API-scope checks, with zero failures. It performs no numeric orbit or tree evaluation. Complete original source bytes are stored with `.lean.txt` archive suffixes. Original static lookup, snapshot, provenance, exact search responses, 和 both API extraction reports are retained.

The initial API report included equation-style proof clauses in the generic invariant's extracted type. The selected report corrects only that extraction boundary; the original report remains intact. No Lean source changed.

The separate Root-requested thin late8 wrapper is future source work; it is not part of this read-only recovery packet.
