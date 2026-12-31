// Run only the pure author checks and local fixture; no Lean invocation.
const fs = require("fs");
const check = require("./AUTHOR_CHECK.js");
const fixture = require("./LOCAL_FIXTURE_CHECK.js");
const input = JSON.parse(fs.readFileSync("COMPLETE_INPUTS.json", "utf8"));
const result = check(input);
const local = fixture();
const expected = JSON.parse(fs.readFileSync("ACTUAL_CHECKS.json", "utf8"));
const expectedLocal = JSON.parse(fs.readFileSync("LOCAL_FIXTURE_RESULT.json", "utf8"));
if (JSON.stringify(result) !== JSON.stringify(expected)) throw new Error("author result mismatch");
if (JSON.stringify(local) !== JSON.stringify(expectedLocal)) throw new Error("local fixture mismatch");
if (result.failed || local.failed) throw new Error("checks failed");
console.log(JSON.stringify({author_checks: result.checked, local_checks: local.checked, failed: 0, native_actions: 0}, null, 2));
