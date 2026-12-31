// Run with: node REPRODUCE.js <peer-directory>
// Pure text/source checks and two new bounded arithmetic cells. No Lean execution.
const fs = require("fs"), path = require("path");
const root = process.argv[2] || __dirname;
const inputs = JSON.parse(fs.readFileSync(path.join(root,"INPUTS.json"),"utf8"));
const H = new Function(inputs.utilities.hash)();
const D = new Function("return " + inputs.utilities.declaration)();
const check = new Function(fs.readFileSync(path.join(root,"CHECK.js"),"utf8"))();
const actual = check(inputs,H,D);
const expected = JSON.parse(fs.readFileSync(path.join(root,"RESULT.json"),"utf8"));
if (JSON.stringify(actual)!==JSON.stringify(expected)) throw new Error("Reproduction differs");
if (actual.failed) throw new Error("Review checks failed");
process.stdout.write(JSON.stringify({passed:actual.passed,failed:actual.failed,native_actions:0})+"\n");
