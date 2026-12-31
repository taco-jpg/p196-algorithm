"use strict";
const fs=require("fs"),{build}=require("./closure_builder.js");
const I=JSON.parse(fs.readFileSync("complete_inputs.json","utf8"));
const r=build(I);
const names={core:"dependency_plan.core.json",nine:"dependency_plan.nine.json",core_nine:"dependency_plan.fixed2.json",extended_three:"dependency_plan.fixed3.addendum.json",env_union:"env_source_union.fixed2.json",env_union_three:"env_source_union.fixed3.addendum.json"};
for(const [key,file]of Object.entries(names)){
 const actual=JSON.stringify(r.plans[key],null,2)+"\n";
 if(actual!==fs.readFileSync(file,"utf8"))throw new Error("Plan mismatch: "+file);
}
if(JSON.stringify(r.compatibility,null,2)+"\n"!==fs.readFileSync("overlap_compatibility.json","utf8"))throw new Error("Compatibility mismatch");
process.stdout.write(JSON.stringify({status:r.status,passed:r.passed,failed:r.failed})+"\n");
