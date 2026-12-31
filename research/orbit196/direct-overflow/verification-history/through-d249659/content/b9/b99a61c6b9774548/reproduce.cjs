const fs = require("node:fs");
const path = require("node:path");
const root = process.argv[2] || __dirname;
const read = name => fs.readFileSync(path.join(root, name), "utf8");
const input = JSON.parse(read("inputs.json"));
const primary = new Function(read("enumerate.js"))()(input);
const validation = new Function(read("validate.js"))()(input, primary);
process.stdout.write(JSON.stringify({primary, validation}, null, 2) + "\n");
process.exitCode = primary.checks.some(c => c.status !== "PASS") || validation.counts.failed ? 1 : 0;

