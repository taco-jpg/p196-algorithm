return function buildGuardedCoordinator(s,I,H) {
"use strict";const c=I.config,D=I.donor,pin=H.pinText;
function put(p,r){s.raw[p]=r;s.files[p]={path:p,mode:"100644",...pin(r)};}
function work(path,fn){
 const old=D[path];if(typeof old!=="string")throw Error("Missing program "+path);
 if(s.program_derivations.some(x=>x.path===path))throw Error("Program already constructed "+path);
 let text=old;const operations=[];
 function swap(before,after,label,count){
  if(before===after)return;
  const offsets=[];let at=0;while((at=text.indexOf(before,at))>=0){offsets.push(at);at+=before.length;}
  if(count!==undefined&&offsets.length!==count)throw Error(path+" "+label+": expected "+count+", got "+offsets.length);
  if(!offsets.length)throw Error(path+" missing "+label);
  text=text.split(before).join(after);operations.push({label,before,after,count:offsets.length,before_offsets:offsets});
 }
 function maybe(a,b,label){if(text.includes(a))swap(a,b,label);}
 function rename(){
  maybe(c.template.prefix,c.new_prefix,"current package");
  maybe("reproduction/actual196_candidate110_split21_41ada/new_negative_probe_0001/bool_projection_repair_0001/source_preparation",c.target.source_prefix,"current source prefix");
  maybe("Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001",c.target.namespace,"qualified theorem namespace");
  maybe("NativeRefinements.NewNegativeConstraints0001","NativeRefinements.GuardedHornSeparation0001","theorem namespace suffix");
  maybe("Candidate110NewNegativeConstraints",c.target.short_name,"logical module basename");
  maybe("candidate110_new_negative22","guarded_horn_separation_0001","runtime and staging");
  maybe("candidate110-new-negative22","guarded-horn-separation-0001","protocol and workflow");
  maybe("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_BOOL_PROJECTION_REPAIR_SOURCE_API","GUARDED_HORN_SEPARATION_0001_SOURCE_API","current source API status");
  maybe("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS","GUARDED_HORN_SEPARATION_0001","current operation statuses");
 }
 fn({swap,maybe,rename});
 let inverse=text;for(const o of [...operations].reverse())for(let k=o.before_offsets.length-1;k>=0;k--){const p=o.before_offsets[k]+k*(o.after.length-o.before.length);if(inverse.slice(p,p+o.after.length)!==o.after)throw Error("Inverse position "+path);inverse=inverse.slice(0,p)+o.before+inverse.slice(p+o.after.length);}
 if(inverse!==old)throw Error("Inverse body "+path);
 put(path,text);s.program_derivations.push({path,template_commit:c.template.commit,template_status:"INDEPENDENT_SOURCE_REVIEW_PUBLISHED",before:pin(old),after:pin(text),operations,operation_count:operations.length,substitution_count:operations.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,source_evaluations:0});
}

work("run_first_compile.py",({swap,maybe,rename})=>{
 const oldPlan=JSON.parse(D["plan.json"]);
 swap(JSON.stringify(oldPlan.endpoints),JSON.stringify(c.target.endpoints),"two exact ordered qualified endpoints",1);
 rename();
 swap("PLAN_SHA = '"+H.pinText(D["plan.json"]).sha256+"'","PLAN_SHA = '"+s.files["plan.json"].sha256+"'","current plan identity",1);
 const rows=[
 ["review['endpoint_count'] == 3","review['endpoint_count'] == 2"],
 ["plan['endpoint_count'] == 3","plan['endpoint_count'] == 2"],
 ["'target_axiom_print_commands': 3","'target_axiom_print_commands': 2"],
 ["official['fresh_endpoint_audits'] == 3","official['fresh_endpoint_audits'] == 2"],
 ["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 2"],
 ["plan['source_bytes'] == 124099","plan['source_bytes'] == 2749"],
 ["official['source_bytes'] == 124099","official['source_bytes'] == 2749"],
 ["len(parent_inventory['files']) == 5","len(parent_inventory['files']) == 4"],
 ["plan['first_timeout_seconds'] == 600 and plan['official_timeout_per_step'] == 180","plan['first_timeout_seconds'] == 60 and plan['official_timeout_per_step'] == 60"],
 ["cr['timeout_seconds'] == 600","cr['timeout_seconds'] == 60"],
 ["'--group', GROUP, '--seconds', '600'","'--group', GROUP, '--seconds', '60'"],
 ["child(plan['compiler_command'], STATE / 'compile_helper.log', 660, sanitized_environment())","child(plan['compiler_command'], STATE / 'compile_helper.log', 180, sanitized_environment())"],
 ["child(command, STATE / 'official_wrapper.log', 420, sanitized_environment())","child(command, STATE / 'official_wrapper.log', 180, sanitized_environment())"]
 ];
 for(const[a,b]of rows)swap(a,b,"current executable scalar: "+a,1);
 swap(", 124099)",", 2749)","three exact source byte guards",3);
 swap(oldPlan.source_api_review_sha256,c.independent_source_API.record.sha256,"current source/API peer",1);
 swap(oldPlan.source_sha256,c.target.source.sha256,"current source hash",1);
 maybe("new_negative22_current_accepted_dependencies","guarded_horn_current_accepted_dependencies","guard import namespace");
 maybe("fresh three-endpoint audit","fresh two-endpoint audit","endpoint caption");
 maybe("audit of the three exact endpoints","audit of the two exact endpoints","next-stage caption");
 maybe("Five exact published current mathematical-source custody inputs","Four exact published current mathematical-source custody inputs","current source inventory caption");
});
return s;
}