# How many decimal columns does a certificate have to check?

**P196 remains open.** These results bound a complete test at a specified number of DFA states. They supply neither a passing transition table nor an invariant for the actual orbit.

## Exact result

All names below are in `Fusion196.PhysicalWidth`. The source and audit scripts have a final `.in` extension to keep this research checkpoint outside the active build.

* [PhysicalRows](PhysicalRows.lean.in) proves `edge_iff_width` and `closed_iff_width`. Every physical input edge of an N-state DFA has the same pair of endpoint cells on an admissible input of width strictly below 92 N². Both centers, including their presence or absence, are preserved. The threshold applies to the input. The successor may gain a digit.
* [ForbiddenRows](ForbiddenRows.lean.in) proves `forbidden_iff_width` and `safe_iff_width`. A forbidden cell always has a bad representative of width at most 2 N + 1. Keeping the initial position distinct preserves the positive outer coefficient even when the suffix contains zeros.
* [FiniteCertificate](FiniteCertificate.lean.in) proves `fixed_certificate_iff_narrow`. For fixed transitions, some completion passes the original literal 196 Boolean checker exactly when no route of fewer than 11 N edges reaches a forbidden cell using these two width limits. Each edge and the final forbidden test may use different representatives. There is no implication that a failing abstract route is a trajectory of the integer 196.
* `bounded_certificate_iff` quantifies over all tables with N states. `fixed_budget_compactness` allows the candidate table to change with the tested width while keeping N fixed. There is no conclusion for unbounded state growth.

## The guard interface

[ShortTrace](ShortTrace.lean.in) deletes loops while keeping a map to the original step indices. [PrefixTransport](PrefixTransport.lean.in) transports the input and output readings through exactly those steps, including the terminal extra. In `physical_row` any list covering the original prefix triples gives an input width strictly less than twice the list length. A triple contains the literal carry state, an arbitrary input observer and the primary output state. The theorem requires proof that the list covers every prefix on that row. It does not validate a sampled list.

`guarded_row` takes a K-state input guard G and an N-state learner M. It preserves both input cells and the M output cell at width below 92 K N². A separate proof of guard stability is still required when using this result as an invariant. The guard is absent from the output coordinate.


## Reproduction and evidence

Base commit `24312e308a8bac32b6d3105f1531c98e688690c3`. The original [bounded route theorem](https://github.com/taco-jpg/p196-algorithm/blob/24312e308a8bac32b6d3105f1531c98e688690c3/lean/P196/FoldedDFAMonitor/TerminalSaturation/Bounded.lean) supplies the abstract length cutoff. The [canonical certificate equivalence](https://github.com/taco-jpg/p196-algorithm/blob/24312e308a8bac32b6d3105f1531c98e688690c3/lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean) supplies the literal Boolean interface. Existing imports were reused read-only.

All 5 new modules compiled with Lean 4.19.0 and passed official same-object replay with lean4checker `e11f65c651edd58d68ba260015d2bfde5102cd7f`. The 24 theorem audits imported the compiled modules. Only propext, Classical.choice and Quot.sound occur. [Receipt](RECEIPT.json) records commands, exit codes, elapsed seconds, all endpoint axiom sets and hashes for the Lean sources, saved objects, imports and logs. [Evidence bundle](evidence.tar.gz) contains those new sources, objects, original logs, failed attempts and the check script. No full repository verification or active catalog integration is claimed.

SHA-256 for the 503062-byte bundle is `c5174dac5bf77f956aff94168d6ac9ec55474d46ccc7619f3e518b40b7c54684`.

To inspect the original logs, extract the bundle in a clean directory. To reproduce with a matching prebuilt dependency closure, point LEAN_PATH at the extracted directory followed by that closure. The final module requires the TerminalSaturation.Bounded object. The pinned checker must be on PATH. Run the following from the extracted directory, keeping the archived evidence separate.

```sh
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$PROVIDER_ROOT"
export checker="$(command -v lean4checker)"
python3 check.py ShortTrace PrefixTransport PhysicalRows ForbiddenRows FiniteCertificate
```

Each module uses `lean -o Module.olean Module.lean`, `lean4checker Module` and `lean AuditModule.lean`, with the actual names and output recorded in the receipt and bundle. New runs can change object hashes if paths differ.
