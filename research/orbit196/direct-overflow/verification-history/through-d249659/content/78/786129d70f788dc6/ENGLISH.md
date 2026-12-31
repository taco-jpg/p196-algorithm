> **English reading copy.** # Complete English companion Frozen original: research/orbit196/direct-overflow/verification-history/through-d249659/content/78/786129d70f788dc6/README.md Original Git blob: 786129d70f788dc6c6292468eb2d9037495c8f60 Original SHA256: 35b68fe563b9c5b2a693e75a564869b5eb570330f6a7af526ea23addc3f0eb90 This is a complete reading copy. The original bytes, historical identities, qualifications and execution statuses remain authoritative. This companion supplies no new execution, theorem acceptance or current authority. ---

# BFwdW3LateEightExclusions — source-only thin reuse

One new public theorem excludes the eight requested pair-prefixes on the same canonical actual row under the explicit guard `100 ≤ t`.

```lean
theorem actual_late_eight_prefixes_excluded
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (ht : 100 ≤ t) :
    wordPrefix (columnSum d L) 3 ≠ [11,14,2] ∧
    wordPrefix (columnSum d L) 3 ≠ [11,14,11] ∧
    wordPrefix (columnSum d L) 3 ≠ [5,17,0] ∧
    wordPrefix (columnSum d L) 3 ≠ [5,17,5] ∧
    wordPrefix (columnSum d L) 3 ≠ [2,18,10] ∧
    wordPrefix (columnSum d L) 3 ≠ [2,18,12] ∧
    wordPrefix (columnSum d L) 3 ≠ [1,9,5] ∧
    wordPrefix (columnSum d L) 3 ≠ [1,9,6]
```

The proof calls the existing accepted `Direct196Overflow.ForwardPrefix.late_prefix_mem` once. Its actual-row membership is reused for each conclusion. The private theorem contains only eight exact lookup-equality obligations in the unchanged tree, using `decide +kernel` source terms. These terms have not been compiled or run. No accepted closure, initial membership, coverage theorem, or supplier was regenerated or replayed.

This thin corollary makes no early-time exclusion or actual-occurrence claim. The original static lookup report is retained verbatim; it is not relabelled as a new kernel result.

## Scope and authority

- Full public theorem assertions:1; explicit conjunction members:8.
- Public predicates/body assertions:0; public axiom endpoints:1.
- Accepted providers:26; pending suppliers:0.
- Nodes:27; project import edges:42; external runtime root:Std.
- Direct project import:`P196.Direct196Overflow.ForwardPrefix`.
- The older source-only late1213 target is not a dependency.

All26 provider records remain literal. They retain exact source/object pins and original Gate12/history-ledger authority qualifications. Raw original receipt bodies remain unavailable, so this packet invents no original action counts or fourth gate. Historical paths are metadata, without a claim of current local presence.

## Validation

The executed author checker passed132 text/identity/import-graph checks, with zero failures. Ten author assessments cover scope, API reuse, lookup obligations, same-row contradiction, and the full audit. No tree, orbit, or Lean computation occurred.

Read-only recovery packet `6f607787e71a1037185612e82159a89be04eb356` preserves complete original coverage sources, static lookup evidence,105 inherited acceptance joins, and the bounded early-time survey. The independent source peer is separate; no independent PASS or native acceptance is claimed in this author packet.

Exact Lean bytes use archival `.lean.txt` suffixes. The dependency plan records intended module/source/audit filenames for later controlled materialization. This packet contains no native command.
