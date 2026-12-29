"use strict";
const {H}=require("./hash_runtime.cjs");
const canon=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
function review(I){
 const eq=(a,b)=>canon(a)===canon(b),rows=[],ok=(name,value)=>rows.push({name,passed:!!value});
 const current=I.currentParser,base=I.baselineParser,d=JSON.parse(I.delta),f=JSON.parse(I.staticText),scope=JSON.parse(I.scopeText),types=JSON.parse(I.typesText),union=JSON.parse(I.unionText),binding=JSON.parse(I.runtimeBinding);
 ok("exact current parser whole pin",eq(H(current),d.current));
 ok("exact baseline whole pin",eq(H(base),d.baseline.pin));
 ok("exact current static whole pin",eq(H(I.staticText),d.static));
 ok("literal generic prefix bytes",current.slice(0,25151)===base.slice(0,25151)&&eq(H(current.slice(0,25151)),d.generic_literal));
 let forward=base;
 for(const [i,x]of d.frames.entries()){ok("current wrapper frame "+(i+1),forward.split(x.before).length-1===x.count);forward=forward.split(x.before).join(x.after);}
 ok("whole current forward reconstruction",forward===current);
 let reverse=current;for(const x of [...d.frames].reverse())reverse=reverse.split(x.after).join(x.before);
 ok("whole baseline reverse reconstruction",reverse===base);
 ok("current corrected source core",f.source_core===binding.source_commit);
 ok("actual source prefix",f.source_prefix===binding.preparation_prefix);
 ok("actual controller whole pin",eq(f.controller_pin,H(I.controllerText)));
 ok("actual complete scope template",eq(f.scope_template,scope));
 ok("actual complete22 interface inventory",eq(f.fullTypes,types));
 ok("actual148 provider manifest",eq(f.provider_union_pin,H(I.unionText)));
 const objects=Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]));
 ok("all148 actual old object identities",eq(f.expectedOldObjects,objects));
 ok("current9/22/27/148/157 counts",eq(f.fixed_counts,{modules:9,endpoints:22,native_stages:27,retained_providers:148,prospective_modules:157}));
 ok("literal strict stage pin",eq(f.native_stage_pin,binding.strict_native_stage));
 ok("exact five freeze fields",eq(f.freeze_fields,binding.allowed_scope_freeze_fields));
 ok("fixed original checker",f.expectedCheckerSha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 ok("workflow name exact",I.workflowText.startsWith("name: "+f.expected_workflow_name+"\n"));
 for(const [role,name]of Object.entries(f.expected_step_names))ok("workflow step exact "+role,I.workflowText.split("      - name: "+name+"\n").length===2);
 ok("literal workflow path and job",f.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml"&&f.expected_job_name==="standalone");
 return{status:rows.every(x=>x.passed)?"PASS":"FAIL",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,rows,parser_invocations:0,native_acceptance:false};
}
module.exports={review};
