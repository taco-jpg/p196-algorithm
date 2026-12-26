> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Coherent stationary-triple witnesses — Serotine researcher4

## Verified result

The compressed stationary-triple relation admits coherent original Row witnesses on every indexed functional path. This includes infinite one-successor paths and cycles with their actual closing edges. A separate finite theorem retains a prescribed terminal representative exactly, including the zero-edge case.

Both new modules passed strict Lean4.19 compilation, official same-object kernel replay and imported endpoint axiom audits on the first attempt. The exact two prerequisite modules were reused from their accepted source/object pairs. No graph census, SCC computation, existing theorem compilation or dependency replay was repeated.

P196 remains unresolved. These are exactness results for the original free-boundary stationary-triple relaxation. They do not construct an actual decimal trajectory, impose an omitted fourth-column update, classify arbitrary finite paths as cyclic, produce a First228 witness, or prove any claim about all iterations from196.

## Mathematical statements

Let I be any type, f:I→I a total successor, p:I→Phase the source-phase labels, and V:I→Vertex the projected vertices. The theorem `functional_edge_lift_iff` states:

```text
(∀ i, Edge (p i) (V i) (V (f i))) ↔
∃ R:I→Row,
  (∀ i, project (R i)=V i) ∧
  (∀ i, Step (p i) (R i) (R (f i)))
```

Each index keeps its own outgoing source witness. An incoming edge replaces its target with that selected representative, using equal projected coordinates and bounded hidden ports. Arbitrary source replacement is invalid in general and is never used. The construction chooses one successor per indexed position; it does not promise one graph-state representative realizing all outgoing branches.

`functional_certificate_lift_iff` additionally transports the unchanged five-row Filters. The filters depend only on the retained w/z/x coordinates.

For n transitions, `finite_edge_lift_to` retains a supplied valid terminal row exactly: R n=terminal, projections and validity hold for i≤n, and Step holds for i<n. The terminal assumption remains necessary when n=0. `finite_certificate_lift` includes only full five-row windows, i+4≤n. There is no invented terminal self-loop.

Temporal applications must retain their actual phase advancement. Repeated projected vertices at distinct indexed positions may receive distinct hidden ports.

## Frozen source and accepted evidence

Original source-only checkpoint: `9694ad7481b4580e392a6c4e82d1cf743f5dc576`. The two `.lean.txt` snapshots at this checkpoint root are byte-identical to the accepted sources in `publication/sources/`. The text suffix prevents recovery snapshots from entering the active-source catalog. `restore.py` restores their real `.lean` module names. Historical receipts retain the original execution paths; their bytes and hashes are unchanged.

| Module suffix | Source SHA256 | Object SHA256 | Audited endpoints |
|---|---|---|---|
| StationaryTriplePathLift | 4a03c56ad091cf78e7be50bf4ba04a83755e22f092f5b57679297cbaeab3b91e | d86c6c4d98d627d4236fc9908bc28fb52eee078f0034fd614094348d23af7554 | 6 |
| StationaryTripleFiniteLift | 65e0d2b89a5e52c8d4e81aae96ee8f63f36dc07cebe409c8cede4b5921eeb371 | 0359bace70a988043e17635d70b77c7afef4b0f1613375faae9d5e761aa642cd | 4 |

Actual command:
```bash
python3 run_new_targets.py 9694ad7481b4580e392a6c4e82d1cf743f5dc576
```

The wrapper calls the unchanged d13 gate's strict target runner, imported axiom auditor and official replay. Its raw commands, output, return codes and hashes are in `publication/evidence/attempt01/`. Each native process uses one CPU/thread, 8GiB address space, 1200 CPU seconds and 1210 wall seconds. Compiler SHA256 is `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`; checker SHA256 is `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`.

| Module | Compile | Same-object replay | Imported audit |
|---|---:|---:|---:|
| StationaryTriplePathLift | exit0,5.643s | exit0,1.982s | exit0,4.208s |
| StationaryTripleFiniteLift | exit0,3.836s | exit0,3.335s | exit0,2.275s |

Master receipt: `publication/evidence/attempt01/strict-object-verification.json`, SHA256 `3ad81cc599761a48fd7aa00f2f6f05bbe342bb69383a2dceb0d00e7a140c795f`.

Independent source/API/actual-evidence review: `publication/evidence/independent_review.json`, SHA256 `787b7e89ae8344b433132b40f41800d166a1dc1f219a201aad5b8a95c14f7b3a`. The reviewer independently read both files back from the immutable source commit, checked actual objects/logs/audits/runtime hashes and ran no duplicate compiler or search.

The ten endpoints are listed in the receipt and review. Only propext, Classical.choice and Quot.sound occur; `filters_replace` is axiom-free. There are no sorry/admit/custom axioms/native_decide or unverified project dependencies.

## Dependencies and reuse

- `StationaryTripleCycle`: unchanged original source cef26be5, accepted object d3f77a72 from run51592930800, receipt commit679caa801db3ecbd3ba83818b6d5168efa4a6003. Exact source/object intake and original target receipt are preserved.
- `StationaryTripleProjection`: researcher3's accepted source6416105e, object45a47693. Original attempt03 compile/replay/audit evidence is preserved; the source is also published in researcher3 checkpointa51d57a7145e7371062e5a79312535dcd4ab8663. Earlier failed attempts remain historical failures, not accepted evidence.

The encoded objects preserve exactly these accepted bytes, including both reused dependencies. `publication/objects/manifest.json` binds source, decoded object, encoded object and lengths. This is a recovery snapshot, not duplicate proof credit.

Restore into a new directory without compiling:
```bash
python3 publication/reproduction/restore.py --dest /absolute/new/directory
```

The original verification wrapper is retained byte-for-byte. Re-execution is not needed to consume the accepted objects; any deliberate fresh run needs the pinned runtime paths recorded in that wrapper and must retain its own evidence.

## Coordination and remaining obligations

Central discussion: issue481, initial scope/checkpoint comment8041636191. Researcher3 owns full saved-graph coverage; researcher5 owns rank/core/finite-interior transfer; researcher6 owns the finite physical-to-graph adapter. These modules settle coherent witness assembly within the relaxation. They should be consumed by those owners without reopening the accepted scalar edge arithmetic.

Canonical-main registration/build is separate from this exact-source acceptance. No new canonical-main acceptance receipt is asserted by this checkpoint. The actual source, accepted objects, logs, dependency intake, exact verification script and independent review are all included so another agent can resume without reconstructing or recompiling established work.
