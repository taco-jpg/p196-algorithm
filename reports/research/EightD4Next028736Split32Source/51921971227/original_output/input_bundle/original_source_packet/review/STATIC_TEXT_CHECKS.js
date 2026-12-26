function(){
 const P="d4next028736source:",pin=eval(load("second03recover:pin_source")),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,ok,evidence){checks.push({name,status:ok?"PASS":"FAIL",evidence});if(!ok)throw Error(name);}
 const cfg=load(P+"config"),src=load(P+"sources"),dep=load(P+"dependencies").value,oldD=load(P+"previous_dependencies").value;
 const orig=load(P+"original257").value,oldCollection=load(P+"original_collection").value.sources,acc=load(P+"current_acceptance").value;
 const inv=load(P+"inverses").value,api=load(P+"API").value,pres=load(P+"preservation").value,cov=load(P+"coverage").value;
 check("exact20 target count",src.length===20,src.length);
 check("exact source bytes",src.reduce((n,x)=>n+x.bytes,0)===26844,26844);
 check("16 child decisions and4 facades",src.filter(x=>x.range.count===32).length===16&&src.filter(x=>x.range.count===128).length===4,[16,4]);
 check("20 distinct modules and endpoints",new Set(src.map(x=>x.module)).size===20&&new Set(src.map(x=>x.endpoint)).size===20,true);
 check("current accepted source root",load(P+"parent").sha===cfg.parent&&load(P+"parent").tree.sha===cfg.parent_tree,{commit:cfg.parent,tree:cfg.parent_tree});
 check("accepted template child identity",acc.accepted_targets.some(x=>eq(x.source,{git_blob:load(P+"previous_child").git_blob,sha256:load(P+"previous_child").sha256,bytes:load(P+"previous_child").bytes})),load(P+"previous_child").git_blob);
 check("accepted template facade identity",acc.accepted_targets.some(x=>eq(x.source,{git_blob:load(P+"previous_facade").git_blob,sha256:load(P+"previous_facade").sha256,bytes:load(P+"previous_facade").bytes})),load(P+"previous_facade").git_blob);
 check("original646 context unchanged",eq(dep.actual_input,oldD.actual_input)&&dep.actual_input.pairs===646,dep.actual_input);
 check("all203 full records",Object.keys(dep.exact_accepted_records).length===203&&eq(dep.exact_accepted_records,oldD.exact_accepted_records),203);
 const visited=new Set(),std=new Set(dep.standard_library_dependencies);
 function visit(m){if(visited.has(m))return;const r=dep.exact_accepted_records[m];if(!r){if(!std.has(m))throw Error("external import "+m);return;}visited.add(m);for(const i of r.imports||[])visit(i);}
 dep.external_direct_imports.forEach(visit);
 check("independent recursive external closure",eq([...visited].sort(),Object.keys(dep.exact_accepted_records).sort()),{count:visited.size,standard:[...std]});
 for(const m of dep.required_accepted_modules){const r=dep.exact_accepted_records[m];check("full accepted record "+m,eq(r,oldD.exact_accepted_records[m]),{record_sha256:pin(JSON.stringify(r)).sha256,source_sha256:r.source_sha256,object_sha256:r.object_sha256,provenance_preserved:true});}
 const names=new Set(src.map(x=>x.module)),order=src.map(x=>x.module);
 for(const s of src){
  check("source identity "+s.module,eq(pin(s.text),{git_blob:s.git_blob,sha256:s.sha256,bytes:s.bytes}),{git_blob:s.git_blob,sha256:s.sha256,bytes:s.bytes});
  const im=[...s.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  check("exact imports "+s.module,eq(im,s.imports)&&im.every(m=>names.has(m)||dep.external_direct_imports.includes(m)),im);
  check("topological order "+s.module,im.filter(m=>names.has(m)).every(m=>order.indexOf(m)<order.indexOf(s.module)),im.filter(m=>names.has(m)));
  const type="theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) "+s.range.start+" "+s.range.count+" :=";
  check("universal public type "+s.module,s.text.includes(type),type);
  check("one public theorem and one print "+s.module,(s.text.match(/^theorem /gm)||[]).length===1&&(s.text.match(/^#print axioms valid$/gm)||[]).length===1,true);
  check("unchanged options "+s.module,eq(s.text.match(/^set_option .+$/gm),oldD.targets[0].options),oldD.targets[0].options);
  check("only existing proof ingredients "+s.module,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.text),true);
  check("exact private decisions and joins "+s.module,(s.text.match(/decide \+kernel/g)||[]).length===s.private_decisions&&(s.text.match(/ValidRange\.join/g)||[]).length===s.typed_joins,{decisions:s.private_decisions,joins:s.typed_joins});
  const d=inv.template_derivatives.find(x=>x.module===s.module),base=load(P+(s.range.count===32?"previous_child":"previous_facade")).text;
  let forward=base;for(const g of d.groups){check("template occurrence "+s.module+" "+g.name,forward.split(g.before).length-1===g.occurrences,g.occurrences);forward=forward.split(g.before).join(g.after);}
  let reverse=s.text;for(const g of [...d.groups].reverse())reverse=reverse.split(g.after).join(g.before);
  check("whole template forward/inverse "+s.module,forward===s.text&&reverse===base,{groups:d.groups.length,baseline:d.baseline,derived:d.derived});
  if(s.range.count===32)check("new child absent from retained original288 source list "+s.module,!oldCollection.some(x=>x.module===s.module),true);
 }
 check("exact inverse group totals",eq(inv.group_counts,{child:48,facade:28,original_facade:16}),inv.group_counts);
 for(const d of inv.original_four_facade_derivatives){
  const old=load(P+"selected_original_sources").find(x=>x.module===d.module),s=src.find(x=>x.module===d.module);
  let f=old.text;for(const g of d.groups){check("original span occurrence "+d.module+" "+g.name,f.split(g.before).length-1===g.occurrences,g.occurrences);f=f.split(g.before).join(g.after);}
  let r=s.text;for(const g of [...d.groups].reverse())r=r.split(g.after).join(g.before);
  check("complete original128 inverse "+d.module,f===s.text&&r===old.text,{original:old.pin,derived:pin(s.text)});
  check("original public header and footer "+d.module,old.text.includes(d.header)&&s.text.includes(d.header)&&old.text.endsWith(d.footer)&&s.text.endsWith(d.footer),{header:d.header,footer:d.footer});
  check("original unstarted record exact "+d.module,orig.unstarted_original_records[d.module].sha256===old.pin.sha256&&orig.unstarted_original_records[d.module].bytes===old.pin.bytes,{source:old.pin});
 }
 const decisions=src.filter(x=>x.range.count===32).sort((a,b)=>a.range.start-b.range.start);
 check("contiguous disjoint512 decision coverage",decisions.every((s,i)=>s.range.start===28736+32*i&&s.range.count===32)&&decisions.at(-1).range.end_exclusive===29248,{start:28736,end_exclusive:29248,count:512});
 check("accepted coverage disjoint",decisions.every(s=>acc.accepted_D4_after.coverage.every(([a,b])=>s.range.end_exclusive<=a||s.range.start>=b)),acc.accepted_D4_after.coverage);
 check("16 same-cohort edges",dep.same_cohort_edges.length===16,dep.same_cohort_edges);
 for(const j of api.typed_applications){const f=src.find(x=>x.module===j.module),right=j.start+j.left,end=right+j.right;check("typed join "+j.module+" "+j.name,(j.left===32&&j.right===32||j.left===64&&j.right===64)&&j.start>=f.range.start&&end<=f.range.end_exclusive,{start:j.start,left:j.left,right:j.right,right_start:right,end_exclusive:end,same_hI:true});}
 check("12 typed joins",api.typed_applications.length===12,12);
 check("four prior accepted names excluded",pres.prior4_now_accepted.accepted_replacements.length===4&&pres.prior4_now_accepted.accepted_replacements.every(x=>!names.has(x.module)),pres.prior4_now_accepted.accepted_replacements.map(x=>x.module));
 const classified=[...Object.keys(pres.prior4_now_accepted.original128_records),...pres.current_selected_original4.map(x=>x.module),...pres.other249_order];
 check("original257 partition",classified.length===257&&new Set(classified).size===257&&eq([...classified].sort(),[...orig.unstarted_target_order].sort()),{previously_accepted:4,selected:4,other:249});
 for(const m of pres.other249_order)check("unselected original record preserved "+m,eq(pres.other249_original_records[m],orig.unstarted_original_records[m]),{original_record_sha256:pin(JSON.stringify(orig.unstarted_original_records[m])).sha256});
 check("both1024 facades remain unscheduled",pres.excluded_1024_facades.every(m=>!names.has(m)&&pres.other249_order.includes(m)),pres.excluded_1024_facades);
 check("original30 acceptance metadata preserved",eq(pres.original_accepted30,orig.accepted_prefix),30);
 check("original failed128 metadata preserved",eq(pres.original_failed128,orig.failed_target),orig.failed_target.source);
 check("current accepted ledger unchanged",cov.accepted_before.modules===155&&cov.accepted_before.covered===48192&&cov.new_acceptance_claimed===false,cov.accepted_before);
 check("conditional new ledger arithmetic",cov.conditional_future_after_all20_pass.covered===48192+512&&cov.conditional_future_after_all20_pass.remaining===237443-48192-512&&cov.conditional_future_after_all20_pass.modules===155+20,cov.conditional_future_after_all20_pass);
 check("unknown runtime and acceptance slots stay null",["source_preparation","source_freeze","native_controls","native_run","objects","receipt","canonical_map","independent_peer","mathematical_acceptance"].every(k=>load(P+"contract").value[k]===null),true);
 check("restored source absence is unobserved and guarded",pres.original915f_target_absence_independently_observed===false&&pres.required_future_restored_source_absence_guard===true,true);
 return {schema:"e8-d4-next028736-split32-author-static-checks-v1",status:"PASS_SOURCE_TEXT_AND_METADATA_ONLY_UNCOMPILED",check_count:checks.length,checks,source_files:src.map(({text,...x})=>x),actions:{Lean:0,compiler:0,helper:0,parser:0,source_predicate_evaluations:0,original_API:0,archive_or_object_body:0,ref:0,activation:0},limitations:["Static source/API derivation is not Lean compilation.","Restored915f target absence remains a future runtime guard.","No actual new input map or theorem acceptance is created."]};
}
