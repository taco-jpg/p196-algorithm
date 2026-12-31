# A0 source-readiness correction

This packet resolves the distinct reviewer finding A0-TACTIC-01. It preserves both original source files and all original audits in the already published packet f0e3641d077f01e9805a913a6d1a4212662efb41. Each selected source replaces one unsupported bare `by_contra` use with `apply Classical.byContradiction` and the identical introduced binder. Each source grows by exactly 32 bytes. No mathematical statement, predicate body, import, audit, provider or graph edge changes.

The complete forward/inverse inputs and actual 31/0 JavaScript checks are included. Use hash helper e0e5a86364cdd78baabc299924195095651911e8 and Lean-declaration parser fab9bb617a18bd175f31bec0cb4e6ff663dcf507:

```js
const fs = require('node:fs');
const H = new Function(fs.readFileSync('hash.js', 'utf8'))();
const P = new Function(fs.readFileSync('parse.js', 'utf8'))();
const check = new Function(fs.readFileSync('check_delta.js', 'utf8'))();
const result = check(JSON.parse(fs.readFileSync('delta_inputs.json', 'utf8')), H, P);
process.stdout.write(JSON.stringify(result, null, 2) + '\n');
process.exitCode = result.failed ? 1 : 0;
```

This is a proof-tactic source successor, not a compiler/native failure repair. Both targets remain SOURCE_ONLY_UNCOMPILED. The ongoing distinct reviewer owns the full source/API verdict and focused delta review.
