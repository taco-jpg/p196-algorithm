# Reproduce the independent H4/P9 source review

Use repository taco-jpg/p196-algorithm. Read every exact UTF-8 Git blob named by records in INPUTS.json; map each role to its complete raw string. Read check_h4_rejoin_independent.js by its immutable identity. Execute only the pure JavaScript expression:

```javascript
const result = Function("I", "M", checkerSource)(rawInputs, manifest.records);
const report = JSON.stringify(result, null, 2) + "\n";
```

Compare report byte-exactly with REPORT.json. Selected result: 1657/1657. The checker also reproduces the author-selected 515/515 report 和 original 514/515 report byte-exactly. No Lean, native binary, host process, provider proof, scalar enumeration, network mutation or ref operation is performed by this checker.

The initial independent observer report 1655/1657 is preserved at 1242fc5858bedb8b64af27e29076da9fc747ab0c; its checker is ee46c7f0bbf7372c66a8def359326f68841df8f1. The two expected-form corrections in OBSERVER_CORRECTION.json apply only to the Nat-valued nextColumns audit; the candidate source/public/full audit bytes are unchanged. The correction record also preserves the initial nonunique replacement precheck rejection.

INPUTS references earlier author carriers 和 original records. Those complete bodies are not nested in the peer complete. The 43 roles resolve to 37 unique immutable blobs. This is source/API/DATA verification, not elaboration or native admission.
