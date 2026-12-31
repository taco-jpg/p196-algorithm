# Reproduce the author source checks

The complete input JSON embeds every consulted supplier body, exact source/audit contracts, the literal parent plan, the saved new coefficient result, and the hash/parser libraries. It does not contain native objects.

Run the JavaScript checker against author_inputs.json in an ordinary JavaScript runtime. The checker returns the actual passed/failed counts and individual observations. It validates saved new scalar profiles, without recomputing any accepted inverse graph.

Example with Node.js:
```js
const fs = require("fs");
const input = JSON.parse(fs.readFileSync("author_inputs.json", "utf8"));
const check = new Function(fs.readFileSync("check_author.js", "utf8"))();
process.stdout.write(JSON.stringify(check(input), null, 2) + "\n");
```

The selected recorded author result is453 passed and0 failed. The first451/2 result is preserved: one malformed generated full-audit projection header and one checker-only comment match. The complete original input/checker and exact correction record preserve that history. No Lean/native execution is represented by either result.

The new local diagnostic is a separate executable JavaScript function body and its saved result. It only checks the newly requested local coefficient equations. Its surviving rows are not actual-occurrence evidence.

A future native intake must preserve all pending-source qualifications, import the selected sources and exact audits, and perform its own required gates. This packet author does not invoke those gates.
