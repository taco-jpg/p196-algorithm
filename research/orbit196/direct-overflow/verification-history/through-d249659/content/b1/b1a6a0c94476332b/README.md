# A0 predicate-audit boundary correction

The two selected Lean source files remain exactly the proof-tactic successors from packet 9300435d95d0f93fb8cbb892bfbcb41cf22a2d95. This packet corrects the independent finding A0-AUDIT-02: the first thin predicate audit and contract accidentally included the following private helper because the original declaration extractor did not recognize `private theorem` as a boundary.

The thin full audit loses exactly 1,229 bytes: the appended private helper. Its exact forward/inverse text is preserved in REPAIR.json. The core full audit and both imported audits remain unchanged. The updated contracts bind the already selected source pins; the thin contract also removes the same malformed suffix. The selected dependency plan changes only the thin audit pin relative to the prior tactic plan. All 124 accepted rows, two pending parents, 128 nodes and 197 project edges remain literal.

All three actual source predicates and the original definition_inverse.json were inspected. The inverse file is clean and remains byte-identical. The new bounded declaration extractor recognizes modifier-prefixed declaration boundaries; targeted fixtures prevent this private/protected boundary defect from passing the same formatter check again. It is not a substitute for native Lean elaboration.

The updated complete author input and executable checker produce 467 passed checks and zero failures. Fourteen new checks cover the exact audit/contract inverse, clean predicate boundaries and preserved inverse metadata. No inverse-profile computation, accepted theorem replay, Python/native execution or object acquisition was performed. Original malformed audit, contracts, checker and prior result remain explicitly preserved, not relabeled as a native failure.

Reproduce the source checks with:

```js
const fs = require('node:fs');
const check = new Function(fs.readFileSync('check_author.js', 'utf8'))();
const result = check(JSON.parse(fs.readFileSync('author_inputs.json', 'utf8')));
process.stdout.write(JSON.stringify(result, null, 2) + '\n');
process.exitCode = result.failed ? 1 : 0;
```
