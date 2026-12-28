import {readFileSync} from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),names=["COMBINED_REVIEW.json","SOURCE_CHECKS.json","REPORT_CHECKS.json","INPUTS.json","INPUT_REFERENCES.json","check_source.cjs","check_report.cjs","hash_runtime.cjs","ARTIFACT_PINS.json","run_returned_runner.cjs"];
const F=Object.fromEntries(names.map(n=>[n,readFileSync(new URL(n,import.meta.url),"utf8")]));
const result=require("./run_returned_runner.cjs")(F);
console.log(JSON.stringify(result,null,2));
