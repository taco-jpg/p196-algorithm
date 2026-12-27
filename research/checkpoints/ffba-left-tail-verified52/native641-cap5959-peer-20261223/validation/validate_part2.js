function(F,O,Q,H,P,rawFunctions){
const checks=[],c=(n,v)=>checks.push({name:n,pass:Boolean(v)}),eq=(n,a,b)=>c(n,JSON.stringify(a)===JSON.stringify(b)),cache=new Map(),id=t=>{if(!cache.has(t))cache.set(t,H.id(t));return cache.get(t);},pin=(n,t,p)=>{const q=id(t);eq(n+".bytes",q.bytes,p.bytes);eq(n+".sha256",q.sha256,p.sha256);eq(n+".git_blob",q.git_blob,p.git_blob??p.git_blob_computed);},J=p=>JSON.parse(F[p]),K=p=>JSON.parse(O[p]);
const delta=J("author_evidence/complete_control_delta.json"),positions=(t,s)=>{const r=[];for(let i=t.indexOf(s);i>=0;i=t.indexOf(s,i+s.length))r.push(i);return r;};
const allStages={...delta.executable_stages,"workflow.template.yml.txt":delta.workflow};
eq("56_executable_stages",Object.values(allStages).reduce((n,r)=>n+r.stages.length,0),56);
for(const [path,d]of Object.entries(allStages)){
pin("delta_before."+path,O[path],d.before);pin("delta_after."+path,F[path],d.after);
let cur=O[path];for(let i=0;i<d.stages.length;i++){const s=d.stages[i],p=positions(cur,s.old);eq("stage."+path+"."+i+".old_positions",p,s.before_positions);eq("stage."+path+"."+i+".count",p.length,s.occurrences);const inserted=p.map((x,j)=>x+j*(s.replacement.length-s.old.length));cur=cur.split(s.old).join(s.replacement);eq("stage."+path+"."+i+".new_positions",inserted,s.after_positions);c("stage."+path+"."+i+".inserted_bytes",inserted.every(x=>cur.slice(x,x+s.replacement.length)===s.replacement));}
eq("whole_forward."+path,cur,F[path]);for(let i=d.stages.length-1;i>=0;i--){const s=d.stages[i];c("inverse."+path+"."+i+".new_positions",s.after_positions.every(x=>cur.slice(x,x+s.replacement.length)===s.replacement));for(const x of [...s.after_positions].reverse())cur=cur.slice(0,x)+s.old+cur.slice(x+s.replacement.length);eq("inverse."+path+"."+i+".restored_positions",positions(cur,s.old),s.before_positions);}eq("whole_inverse."+path,cur,O[path]);
}
const fr=J("author_evidence/complete_function_review.json").function_identities,rows=[];
for(const path of ["run_new_targets.py","restore_runtime36.py","validate_static.py"]){const a=rawFunctions(O[path]),b=rawFunctions(F[path]);eq("function_names."+path,Object.keys(a),Object.keys(b));for(const name of Object.keys(a)){const q=fr.find(x=>x.path===path&&x.function===name);pin("function_before."+path+"."+name,a[name],q.before);pin("function_after."+path+"."+name,b[name],q.after);eq("function_literal."+path+"."+name,a[name]===b[name],q.literal);rows.push({path,name,before:id(a[name]),after:id(b[name]),literal:a[name]===b[name]});}}
eq("full29_functions",rows.length,29);eq("literal22_functions",rows.filter(r=>r.literal).length,22);
eq("changed7_function_names",rows.filter(r=>!r.literal).map(r=>r.path+":"+r.name),["run_new_targets.py:verify_providers","run_new_targets.py:validate_authority","run_new_targets.py:run","run_new_targets.py:main","restore_runtime36.py:restore","restore_runtime36.py:main","validate_static.py:main"]);
eq("strict_success_verifier",rawFunctions(F["run_new_targets.py"]).verify_success,rawFunctions(O["run_new_targets.py"]).verify_success);
eq("strict_verifier_sha",id(rawFunctions(F["run_new_targets.py"]).verify_success).sha256,"e1b7b5cee3eeac23d8de0dd843b0ea6180038ec8516be505e7bd3586624d2ba6");
for(const file of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"])eq("literal_trusted_control."+file,F[file],O[file]);
const plan=J("target_plan.json"),oldPlan=K("target_plan.json");
eq("full_resource_dictionary",plan.resources,oldPlan.resources);
eq("fixed_resource_values",[plan.resources.rlimit_as_bytes,plan.resources.rlimit_cpu_seconds,plan.resources.subprocess_wall_timeout_seconds,plan.resources.lean_threads,plan.resources.lean_flag,plan.resources.cpu_affinity_slots,plan.resources.max_heartbeats],[8589934592,1200,1200,1,"-j1",1,4000000]);
for(const field of ["root","lean","checker","lean_sysroot","manifest","install_receipt","lean_sha256","checker_sha256","manifest_sha256","installer_sha256","artifact_id","zip_sha256","zip_bytes","regular_file_bytes"])eq("runtime_literal."+field,plan.runtime[field],oldPlan.runtime[field]);
const mf=J("controls_manifest.json");eq("runtime_manifest185",mf.files.length,185);eq("runtime_manifest_unique",new Set(mf.files.map(x=>x.path)).size,185);
for(const r of mf.files){eq("runtime_manifest."+r.path+".bytes",id(F[r.path]).bytes,r.bytes);eq("runtime_manifest."+r.path+".sha256",id(F[r.path]).sha256,r.sha256);}
eq("manifest_no_author_evidence",mf.files.some(x=>x.path.startsWith("author_evidence/")),false);
eq("runtime_asts_literal",mf.python_asts,JSON.parse(O["controls_manifest.json"]).python_asts);
eq("runtime_ast_count",mf.python_asts.length,6);
eq("plan_hash_literal_harness",/^PLAN_SHA = "([^"]+)"/m.exec(F["run_new_targets.py"])[1],id(F["target_plan.json"]).sha256);
eq("plan_hash_literal_runtime",/^PLAN_SHA = "([^"]+)"/m.exec(F["restore_runtime36.py"])[1],id(F["target_plan.json"]).sha256);
eq("core_hash_literal_harness",/^CORE_SHA = "([^"]+)"/m.exec(F["run_new_targets.py"])[1],plan.authority.core_sha256);
c("workflow_manifest_hash",F["workflow.template.yml.txt"].includes("--manifest-sha "+id(F["controls_manifest.json"]).sha256));
const target=plan.targets[0],oldT=oldPlan.targets[12],s=F[target.source_file],os=O[oldT.source_file],sd=J("repairs/leading_d0b314_exact_delta.json");
eq("repair_exactly2_fragments",sd.length,2);eq("repair_names",sd.map(x=>x.theorem),["leading_zero_scalar","phase46_zero_scalar"]);
let working=os;for(const r of sd){eq("repair_old_occurrence."+r.theorem,working.split(r.old_body).length-1,1);pin("repair_old_fragment."+r.theorem,r.old_body,r.old_identity);pin("repair_new_fragment."+r.theorem,r.new_body,r.new_identity);working=working.replace(r.old_body,r.new_body);}eq("repair_whole_forward",working,s);
for(const r of [...sd].reverse()){eq("repair_new_occurrence."+r.theorem,working.split(r.new_body).length-1,1);working=working.replace(r.new_body,r.old_body);}eq("repair_whole_inverse",working,os);
const names=Array.from(os.matchAll(/^(?:(?:private|protected) )?(?:theorem|lemma) (\w+)/gm),m=>m[1]);eq("repair15_headers",names.length,15);
for(const name of names){const a=P.decl(os,name),b=P.decl(s,name);eq("repair_header."+name,a.header,b.header);if(!sd.some(x=>x.theorem===name))eq("repair_other_body."+name,a.full,b.full);}
const defs=Array.from(os.matchAll(/^(?:(?:private|protected) )?(?:def|abbrev) (\w+)/gm),m=>m[1]);eq("repair6_defs",defs.length,6);for(const n of defs)eq("repair_definition."+n,P.decl(os,n).full,P.decl(s,n).full);
const line=(t,re)=>t.split("\n").filter(x=>re.test(x));for(const[n,re]of[["imports",/^import /],["options",/^set_option /],["audits",/^#print axioms /]])eq("repair_literal_"+n,line(os,re),line(s,re));
const rm=JSON.parse(F["adopted_peers/leading_d0b314_root_COMPLETE_PEER_MAP.json"]),rb=JSON.parse(rm.files["BYTE_BINDING.json"]);
pin("Root186_map",F["adopted_peers/leading_d0b314_root_COMPLETE_PEER_MAP.json"],target.source_review.complete_peer_map);
eq("Root186_exact_source",rm.files["source/RootEightPhaseFortyThreeSevenSixZeroLeading.lean"],s);eq("Root186_full_report",rm.files["review.json"],F[target.source_review.path]);eq("Root186_full_binding",rm.files["BYTE_BINDING.json"],F["adopted_peers/leading_d0b314_root_binding.json"]);
for(const r of rb.files)pin("Root186_member."+r.path,rm.files[r.path],r);
eq("old_source_full_Tail468_report",rm.files["adopted_peers/tail468_full_review.json"],F[target.source_review.prior_complete_report_path]);
eq("provider7266_report_adopted",id(F["author_evidence/provider333/Cap7266_review.json"]),{bytes:28239,sha256:"a86ca9f2be1a1bfda5e2d92095d7b1ad0549ddd7ee791ebaf718299c3ec8f557",git_blob:"97f36f44ac4e47164c712c60ba88e137e4c46615"});
eq("provider7266_binding_adopted",id(F["author_evidence/provider333/Cap7266_binding.json"]),{bytes:7621,sha256:"db312535d998cddf5f62fde7082e23c4417b3528422d125ce057fe128446ca40",git_blob:"114abaa32884d1551c185ec9066025347d36cfea"});
eq("Cap9920_full_report_same",F["adopted_peers/native640_cap9920_review.json"],Q["adopted_peers/native640_cap9920_review.json"]);eq("Cap9920_full_binding_same",F["adopted_peers/native640_cap9920_binding.json"],Q["adopted_peers/native640_cap9920_binding.json"]);
return {checks,functions:rows};
}
