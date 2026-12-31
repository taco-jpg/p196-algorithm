const fs = require("node:fs");
const path = require("node:path");
const root = process.argv[2] || __dirname;
const input = JSON.parse(fs.readFileSync(path.join(root, "inputs.json"), "utf8"));
const check = fs.readFileSync(path.join(root, "check.js"), "utf8");
const result = new Function(check)()(input);
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
process.exitCode = result.counts.failed ? 1 : 0;

