import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.dirname(fileURLToPath(import.meta.url));
const input = JSON.parse(fs.readFileSync(path.join(root, "author_inputs.json"), "utf8"));
const checker = fs.readFileSync(path.join(root, "author_checker.js"), "utf8");
const result = new Function("input", checker)(input);
const output = process.argv[2] || path.join(root, "reproduced_checks.json");
fs.writeFileSync(output, JSON.stringify(result, null, 2) + "\n");
console.log(JSON.stringify({ passed: result.passed, failed: result.failed, output }));
if (result.failed !== 0) process.exitCode = 1;
