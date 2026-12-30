const fs = require("node:fs");
const checker = fs.readFileSync("CHECKER.js", "utf8");
const input = fs.readFileSync("INPUT.json", "utf8");
const a = new Function("input", checker)(input);
const b = new Function("input", checker)(input);
if (a !== b) throw new Error("whole report mismatch");
const saved = fs.readFileSync("REPORT.json", "utf8");
if (a !== saved) throw new Error("saved report mismatch");
process.stdout.write(a);
