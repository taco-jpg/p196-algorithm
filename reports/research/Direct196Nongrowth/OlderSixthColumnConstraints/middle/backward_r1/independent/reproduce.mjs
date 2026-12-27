import fs from "node:fs";
import vm from "node:vm";
const here=p=>new URL(p,import.meta.url);
const input=JSON.parse(fs.readFileSync(here("./COMPLETE_INPUTS.json"),"utf8"));
const code=fs.readFileSync(here("./check_delta.js"),"utf8");
const expected=fs.readFileSync(here("./INDEPENDENT_DELTA_REVIEW.json"),"utf8");
const actual=JSON.stringify(vm.runInNewContext("("+code+")")(input),null,2)+"\n";
if(actual!==expected)throw Error("Whole report differs");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_REPRODUCTION",checks:JSON.parse(actual).passed,findings:JSON.parse(actual).findings_count,native:0}));
