import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{reviewTask51}=require("./check_source.cjs"),{reviewTask51Report}=require("./check_report.cjs");
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),"utf8"));
const I=read("INPUTS.json"),R=read("COMBINED_REVIEW.json"),C=reviewTask51(I,H),RC=reviewTask51Report(R,I,H);
if(JSON.stringify(C)!==JSON.stringify(read("CHECKS.json"))||JSON.stringify(RC)!==JSON.stringify(read("REPORT_CHECKS.json")))throw Error("Saved results differ");
const failed=[...C,...RC].filter(x=>!x.pass);console.log(JSON.stringify({source_checks:C.length,report_checks:RC.length,failed,native_acceptance:false}));if(failed.length)process.exitCode=1;
