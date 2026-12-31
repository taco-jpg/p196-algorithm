// Read only. Execute with Node after placing the exact packet bodies together.
// This reruns source/metadata checks only; it does not execute Lean or inverse tables.
import fs from "node:fs";
const I=JSON.parse(fs.readFileSync(new URL("./inputs.json",import.meta.url),"utf8"));
const checker=fs.readFileSync(new URL("./review.js",import.meta.url),"utf8");
const run=new Function(checker+";return checkThinLateExclusion;")();
const actual=run(I);
const expected=JSON.parse(fs.readFileSync(new URL("./actual_checks.json",import.meta.url),"utf8"));
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("Exact recorded result differs");
process.stdout.write(JSON.stringify({status:actual.status,passed:actual.checks_passed,failed:actual.checks_failed})+"\n");
