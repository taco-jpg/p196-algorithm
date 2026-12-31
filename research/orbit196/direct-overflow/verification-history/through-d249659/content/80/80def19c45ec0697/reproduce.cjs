// Reproduce only the frozen author static run; this is not a Lean compilation.
const fs = require("fs");
const crypto = require("crypto");
const input = JSON.parse(fs.readFileSync("complete_inputs.json", "utf8"));
const checker = fs.readFileSync("author_check.js", "utf8");
const sha256 = s => crypto.createHash("sha256").update(s, "utf8").digest("hex");
const result = new Function("I", "SHA", checker)(input, sha256);
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
process.exitCode = result.failed ? 1 : 0;
