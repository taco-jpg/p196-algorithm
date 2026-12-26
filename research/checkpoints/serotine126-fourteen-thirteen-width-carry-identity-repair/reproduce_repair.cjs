"use strict";
const fs=require("node:fs");
const path=require("node:path");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const check=new Function("return "+read("check_repair.js"))();
const H=new Function("return "+read("hash_text.js"))();
const actual=check(JSON.parse(read("AUTHOR_INPUTS.json")),H);
const expected=JSON.parse(read("AUTHOR_CHECKS.json"));
if(JSON.stringify(actual)!==JSON.stringify(expected))throw new Error("repair text/static reproduction mismatch");
if(actual.checks_failed)throw new Error("repair static checks failed");
console.log(JSON.stringify({checks_passed:actual.checks_passed,checks_failed:actual.checks_failed,native_acceptance:false}));

const failure=JSON.parse(read("FAILURE_AND_PROVENANCE.json"));
const failureActual=new Function("return "+failure.checker_source)()(failure.inputs,H);
if(JSON.stringify(failureActual)!==JSON.stringify(failure.binding_result))throw new Error("saved failure binding reproduction mismatch");
if(failureActual.checks_failed)throw new Error("saved failure binding failed");
console.log(JSON.stringify({failure_binding_checks:failureActual.checks_passed,failed:failureActual.checks_failed,original_parser_reexecuted:false}));
