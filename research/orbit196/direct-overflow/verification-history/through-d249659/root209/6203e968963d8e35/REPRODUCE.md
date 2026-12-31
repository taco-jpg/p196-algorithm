# Reproduce the author metadata/source check

The complete input is `ed69fb0b5a99e5967b74ee515fa33629a4e51f68`; the selected checker is `beb10c3d4c382fbdabdf5a35e221c5e9e0b1b414`. Both are literal UTF-8 Git blobs in taco-jpg/p196-algorithm.

Save those exact bodies as inputs.json and author_check.js, respectively. The JavaScript checker body returns one pure function. With an available Node runtime:

```js
const fs = require("node:fs");
const input = JSON.parse(fs.readFileSync("inputs.json", "utf8"));
const check = new Function(fs.readFileSync("author_check.js", "utf8"))();
const result = check(input);
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
if (result.failed !== 0) process.exitCode = 1;
```

The actual selected result is `ec812ce20289d084b40b48b2b713db8e721d4d4e`:818 checks passed,0 failed, plus14 separately written author assessments. Four chosen arithmetic fixtures account for20 of those checks and do not enumerate predecessor sets.

The initial observer `bc71864a6341d7cccb04984feb7ea7babad2ab1b` incorrectly included the imported API name in the open list as an application. Its actual811/9 result `91b96e16d2cf3509c889acb8845f104a5bff6961` and exact one-line inverse `12e1b499d94db4b259fc1aae2f492eb78be51ae6` are preserved. No candidate source, audit, contract, or dependency-plan bytes changed.

This reproduces author source/metadata checks only. No Lean or kernel acceptance is claimed.
