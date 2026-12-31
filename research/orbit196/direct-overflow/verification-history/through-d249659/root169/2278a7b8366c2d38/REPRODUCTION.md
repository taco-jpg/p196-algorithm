# External-runtime inspector distinct source review

The complete input preserves the two candidate files, four whole fixed control bodies, exact existing activation and original generic auditor. The JavaScript checker performs source, metadata and identity checks; it does not execute Python or acquire the runtime.

Use the exact checksum helper e0e5a86364cdd78baabc299924195095651911e8 as hash.js. With the files from this map:

```js
const fs = require('node:fs');
const H = new Function(fs.readFileSync('hash.js', 'utf8'))();
const check = new Function(fs.readFileSync('review.js', 'utf8'))();
const result = check(JSON.parse(fs.readFileSync('review_inputs.json', 'utf8')), H);
process.stdout.write(JSON.stringify(result, null, 2) + '\n');
process.exitCode = result.failed ? 1 : 0;
```

Saved result: 81 passed, zero failed. Ten separate assessments address the control/data distinction and runtime boundary. Six Python regressions are supplied in the candidate but remain NOT_RUN. Dispatcher integration is outside this packet and must preserve ordinary fallback and the unchanged failure counter.
