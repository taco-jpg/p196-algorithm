import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";
import {fileURLToPath} from "node:url";
const base=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(base,n),"utf8");
const H=vm.runInNewContext(read("evidence_utilities.js"));
const checker=vm.runInNewContext("("+read("check_source.js")+")");
const result=checker(JSON.parse(read("AUTHOR_INPUTS.json")),H);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Author result mismatch");
console.log(JSON.stringify({author_checks_passed:result.checks_passed,author_checks_failed:result.checks_failed}));
if(process.argv.includes("--new-scalar-only")){
 const scalar=vm.runInNewContext("("+read("check_new_scalar.js")+")")();
 if(JSON.stringify(scalar)!==JSON.stringify(JSON.parse(read("NEW_SCALAR_DIAGNOSTIC.json"))))throw Error("New scalar result mismatch");
 console.log(JSON.stringify({new_assignments:scalar.assignments,antecedents:scalar.antecedents,failures:scalar.failures}));
}
if(result.checks_failed)process.exitCode=1;

