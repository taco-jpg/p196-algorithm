import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {checkProjectEdgeRepair,checkRepairBindings}=require("./check_control.cjs");
const {checkControlReport}=require("./check_report.cjs");
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),"utf8"));
const S=read("SOURCE_INPUTS.json"),B=read("BINDING_INPUTS.json"),R=read("CONTROL_REVIEW.json");
const source=[...checkProjectEdgeRepair(S,H),...checkRepairBindings(B,H)];
const report=checkControlReport(R,B.contract);
for(const [kind,checks] of [["source",source],["report",report]]){
 const failed=checks.filter(x=>!x.pass);
 process.stdout.write(JSON.stringify({kind,passed:checks.length-failed.length,failed})+"\n");
 if(failed.length)process.exitCode=1;
}
