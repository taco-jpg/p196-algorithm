# Fourth export identity binding — prepared, inactive

This checker completes the existing supplement's provenance chain after the
root-owned Lean gate and three-line export succeed. It performs no proof build,
graph generation, encoding, propagation or solve.

Inputs are the exact accepted verification receipt, exact raw three-line Lean
export, the immutable supplement at9f98064fd76f28007ba885b45b898f08ae8c6f07,
and original model/mapping bytes. The model/mapping can be restored with that
supplement checkpoint's recover_exact_inputs.py. Do not rerun its emitter:
the existing138880 inverse-bit controls are reused by exact receipt/source hashes.

The expected export order is:
1. W20ScalarT240.fourthStages
2. W20ScalarT240.fourthProjectedTable
3. W20ScalarT240.fourthRemovedTable

The checker requires a passed source-bound receipt with all15 Fourth module
kernel keys and the actual240 projected-pair endpoint audit. It compares all
nine stages, all12 projected arrays and all12 removed arrays, then checks the
existing240 clause bindings against actual model.X[t][20/21] and original bits.
No row12 equality is introduced. The output always records activated=false.

Example invocation, filling pins only from the accepted immutable evidence:

```sh
python3 bind_fourth_export.py \
  --supplement /path/to/frozen-supplement \
  --inputs /path/to/exact-restored-inputs \
  --verification /path/to/verification.json \
  --verification-sha256 ACCEPTED_RECEIPT_SHA256 \
  --export /path/to/fourth-export.txt \
  --export-sha256 ACCEPTED_EXPORT_SHA256 \
  --source-commit ACCEPTED_SOURCE_COMMIT \
  --output /path/to/new-binding-receipt.json
```

Preparation status: source only; no accepted Fourth export has been consumed
by this checker at this checkpoint. No original input or supplement is modified.
