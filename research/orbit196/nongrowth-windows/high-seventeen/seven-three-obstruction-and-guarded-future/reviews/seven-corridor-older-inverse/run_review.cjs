const fs = require("fs");
const checker = fs.readFileSync("REVIEWER.js", "utf8");
const input = fs.readFileSync("INPUT.json", "utf8");
const actual = new Function("input", checker)(input);
const expected = fs.readFileSync("REPORT.json", "utf8");
if (actual !== expected) throw new Error("Whole independent report mismatch");
process.stdout.write(actual);
