import { readFileSync } from "node:fs";
const read = name => readFileSync(name,"utf8");
const H=Function(read("authoring/hash_runtime.js")+"\nreturn hashText;")();
const I=JSON.parse(read("authoring/INPUTS.json"));
const check=Function(read("authoring/check_repair.js")+"\nreturn checkRepair;")();
const source=check(I,H);
if(JSON.stringify(source)!==JSON.stringify(JSON.parse(read("authoring/CHECKS.json"))))throw Error("Complete current result differs");
const binding=[
 {name:"whole actual published API",pass:JSON.stringify(JSON.parse(read("API_BINDINGS.json")))===JSON.stringify(I.bound_api)},
 {name:"whole actual published binding",pass:JSON.stringify(JSON.parse(read("binding/ACTUAL_SOURCE_BINDING.json")))===JSON.stringify(I.actual_binding)}
];
if(source.checks_failed||binding.some(x=>!x.pass))throw Error("Current narrow repair failed");
console.log(JSON.stringify({schema:"p196-one-five-nine-ten-explicit-width-returned-reproduction-v1",source_commit:I.source_commit,source,source_checks:source.checks_passed,binding,checks_passed:source.checks_passed+binding.length,checks_failed:0,ordinary_references:I.whole_reference_count,ordinary_reference_bytes:I.whole_reference_bytes,old_suite_executions:0,scalar_census_runs:0,native_processes:0}));
