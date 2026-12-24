# Current retained W23 prefix-profile control

## Completed result

The read-only control completed in functions.exec V8 in 11775 ms after the shared workspace went offline. It used owner checkpoint06d4cba1bd13d032cd013ca16c4a0a163698397e, independently verified all13 retained source blobs, 和 reconstructed the exact fixed CDCL model SHA-256 `f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58`.

Both the current paired root 和 deepest saved frame lose **153 values across48 variables**:96 X values,33 U values,24 V values. The27 prefix-table passes remove93 X values; unchanged physical/pair propagation removes60 more. The next table pass is stationary. No new singleton or contradiction occurs.

| Snapshot | Input values | Output values | Input X values | Output X values |
| --- | ---: | ---: | ---: | ---: |
| Current paired root |195286|195133|82811|82715|
| Current saved cursor |184057|183904|77452|77356|

The two current snapshots have byte-identical deletion records, while their input/output domain arrays differ. These measurements are separate from the older354 checkpoint controls.

**Formal status:** the universal prefix profile proof is pending canonical verification. The153 removals are an actual computation using those literal tables; their admissibility as necessary constraints remains conditional on the pending proof. No cut was activated in the producer.

## Exact cursor 和 scope

The whole saved cursor remains unchanged:52425 nodes,47464 contradictions,20 frames. The deepest stored frame is `x_0_4`, `next=3`; the next value6 was **not selected**. There is no DFS, solver query, new decision, native clause activation, learned-proof access or producer write.

The source model includes16800 original tables 和240 verified inner-pair tables. Its34 completed-prefix blockers are included in the exact model-hash binding but are not propagated in this GAC control. The native CNF 和 learned clauses remain untouched.

The nine literal prefix domains have arities4,4,4,4,3,3,3,3,2 at original rows45..53,125..133,205..213. All27 rows remain distinct. This control does not claim a new Lean theorem, cap witness, UNSAT result, serializer proof or universal per-variable exclusion.

## Reproduction

This branch inherits all current owner sources 和 the exact retained fixture from06d4. Run the Node source on a disposable checkout:

```sh
node research/checkpoints/494839-current-profile-control/control.js
```

The completed offline run used `v8-control-adapter.js` to load those same CommonJS source strings with a read-only virtual filesystem. It implements filesystem/path/hash compatibility; it invokes the original paired builder, unpacker 和 propagator unchanged. Input/model digests are checked before propagation.

To independently reproduce the recorded adapter output under Node 和 compare every saved result-file digest:

```sh
node research/checkpoints/494839-current-profile-control/replay-v8.js
```

This optional Node replay has not been executed in the unavailable local workspace. `EXECUTION.json` identifies the runtime that completed. All initial/intermediate/final domain arrays, active tuple indices, support masks, deletion records 和 receipts are under `results/`.
