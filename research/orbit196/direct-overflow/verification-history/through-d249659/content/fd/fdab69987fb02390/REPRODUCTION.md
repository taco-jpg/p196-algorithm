# Distinct run11 relay source and metadata review

This packet is source/metadata-only. It does not acquire the original artifact, execute Python or run native gates.

Save the complete input as `review_inputs.json`, checker as `review.js`, and exact checksum helper e0e5a86364cdd78baabc299924195095651911e8 as `hash.js`. The checker is a function body that returns the review function. In Node.js:

```js
const fs = require("node:fs");
const H = new Function(fs.readFileSync("hash.js", "utf8"))();
const review = new Function(fs.readFileSync("review.js", "utf8"))();
const result = review(JSON.parse(fs.readFileSync("review_inputs.json", "utf8")), H);
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
process.exitCode = result.failed ? 1 : 0;
```

The saved actual JavaScript result is 303 passed, zero failed. Sixteen separate source/control assessments explain the semantic scope. The original author packet, complete raw code and API records are retained in the inputs; the original 271/1 author checker diagnostic is preserved separately from the selected 272/0 author result. No Python or artifact test is implied.
