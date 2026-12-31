# Reproduce the source-only peer

Load complete_inputs.json and review.js as exact UTF-8 text. In a plain JavaScript/V8 runtime run:

```javascript
const input = JSON.parse(inputsText);
const review = new Function(checkerText)();
const actual = review(input);
if (actual.failed !== 0) throw new Error(JSON.stringify(actual.findings));
```

The checksum helper is embedded with its exact original pin. This is the actual selected572/0 source/contract/graph/custody checker; it never evaluates Lean, a certificate tree, an orbit or native code, and performs no network/file mutation. The old single-key lookup is read as saved evidence, not recomputed. The human whole-source/API assessments are saved separately and in report.json. Running this reproduction has not been additionally claimed.

Expected selected sources: core bef9e986b1492d774274e3febf196b1e97e9e4a7; wrapper98c218679dee1c99c344e899786c99906e705bd3. Native acceptance remains pending.
