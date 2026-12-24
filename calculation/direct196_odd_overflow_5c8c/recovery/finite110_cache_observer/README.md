# Finite110 cache observation

This source-only helper observes the existing checkout's Finite110 source, toolchain, object, and trace. It exports readable existing bytes and a receipt to a NEW directory strictly below RUNNER_TEMP and outside the checkout.

Run from the repository root:

```sh
python3 calculation/direct196_odd_overflow_5c8c/recovery/finite110_cache_observer/observe_finite110_cache.py --output-dir "$RUNNER_TEMP/finite110-cache-observation"
```

The pinned original source is3be5df40d01b1b7a2583097fac19ecb983d4adf2; the original Gate12 report/key/source hashes are constants in the script. The replay formula is exactly SHA256 of the stripped toolchain text followed by object bytes and optional trace bytes, as in unchanged tools/verify.py825200eb. The source hash and raw toolchain hash are checked separately. Every exported payload is hashed during its own streaming copy, with input stability checks.

Missing, mismatched, nonregular, or changing files are explicitly labeled. A missing trace prevents a complete-match status even when an optional-trace key is computable. Exit0 means only that an observation receipt was written. Original proof evidence remains separate; the helper does not authenticate a new proof.

There are no Lean/checker/subprocess/network calls, native-ledger reads/writes, acceptance-entry changes, or writes inside the checkout. It never builds missing objects. Parent owns any future invocation and artifact publication. This exact version has not been executed or syntax-tested locally.
