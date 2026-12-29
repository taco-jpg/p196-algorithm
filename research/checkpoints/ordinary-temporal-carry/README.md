# Reversed carries of the ordinary decimal orbit

This isolated checkpoint is outside the active Lean build. It has no entry in the registry and makes no claim of a P196 solution.

## Row identity

For a positive integer x, write y = step x and z = step y. Form the ordinary pair sums of x at canonical width L. Let c_i be the incoming carry at column i, starting with c_0 = 0, and let g = c_L. Read c_0 through c_(L+g−1) in that order as a decimal numeral R, with c_0 the most significant digit. This convention includes c_L exactly when the addition grows.

The identity z + 99 R = (2 + 9 g)y holds without parity, width, hit, or history restrictions. Evaluate the first normalization in reverse order. Each carry contributes two neighboring powers of ten, which cancel down to 99 times its reversed place value. The growth case requires the extra units digit c_L after reversal.

* [Row.lean](P196/TemporalCarry/Row.lean) gives `two_step`, `two_step_of_representation` and `orbit_row` in namespace `P196.TemporalCarry`.
* [RowAudit.lean](RowAudit.lean) type-checks the exported statements and prints the axioms of the imported object. The three dependency lists contain only `propext` and `Quot.sound`.
* Exact build and replay receipts are in [logs/Row-01](logs/Row-01), with the imported audit in [logs/Row-02](logs/Row-02). All three commands exited 0. The source hash is `9a03793c43ffd526a7305cb34e9f34a317fcf13e890a191434fa3abbc781eaac` and the original object hash is `c2ec29c861c01ab0bbcb0681bfeb9d1762cf5cf97cadcda3b3a901f3dae6c3b9` (SHA-256). The xz transport preserves the checked bytes.

## Inputs and commands

The source base is `24312e308a8bac32b6d3105f1531c98e688690c3`. This uses the unchanged `lean/P196/Foundations/LychrelDigitSums.lean`, Git blob `8a865176625283648a8a20dd2411ed77670eb0a2`, SHA-256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`. The existing object was reused read-only with SHA-256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. The local harness [gate.py](gate.py) pins Lean 4.19.0 and the checker by hash. Each command JSON records its original paths, exit code, elapsed seconds and SHA-256 values. With the checker on PATH, LEAN_PATH set to this directory, and the existing Foundation object available under P196/Foundations, the equivalent commands for each module NAME are

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/TemporalCarry/NAME.olean P196/TemporalCarry/NAME.lean
lean4checker P196.TemporalCarry.NAME
lean -D Elab.async=false -D warningAsError=true -j1 NAMEAudit.lean
```

This checks only the new modules and their imported endpoints. Repository-wide publication gates and main integration are separate.
