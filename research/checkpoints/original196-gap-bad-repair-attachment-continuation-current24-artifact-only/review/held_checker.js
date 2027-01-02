function(i,H){
const out=[],canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const eq=(name,a,b)=>out.push({name,passed:canon(a)===canon(b),...(canon(a)===canon(b)?{}:{actual:a,expected:b})});
const p=i.p,c=i.c,v=i.v,pr=i.pr,b=i.bank,co=p.source_contracts[0],pins=p.pins,om=v.original_manifest,oc=v.original_source_catalog,sy=v.terminal_summary,ad=v.adoption,ac=v.original_actual_authority,adm=v.original_admission_parsed,raw=n=>b.texts[n].text;
const ids=c.sources.map(x=>x.source_identity.git_blob),oldids=oc.sources.map(x=>x.source_identity.git_blob),rows=x=>x.accepted_pairs.concat(x.compiled_proof_providers,x.native_inline_providers),safe=rows(pr).at(-1);
eq("nineteen required original pins",Object.keys(pins).length,19);
for(const [n,id]of Object.entries(pins))eq("complete original "+n,H.ident(raw(n)),id);
eq("current selection",ids,["08a08efcb18dd68cc75d03d783bac603433e2f53","f66276ad5134aef8292251d85c426f079b8e161d","b832173d2245d747840f2706c2589c1295170d18","b87bf2295d6699bb25c02b38ec8797bf7e65a0c7"]);
eq("current audit/count",[c.audit_vector,c.source_count,c.copied_context_count,c.actual_selected_required_union,c.retained_unused_providers],[[1,11,2,5],4,24,24,0]);
eq("selected same-run edges",c.selected_target_dependencies,p.current_same_run_edges);
eq("selected source edges",p.current_same_run_edges.map(x=>[x.consumer_index,x.provider_index,x.source.git_blob,x.required_status]),[[3,2,ids[1],"REQUIRE_FULL_PASS"],[4,2,ids[1],"REQUIRE_FULL_PASS"]]);
eq("current copy count",[pr.count,rows(pr).length],[24,24]);eq("first23 literal",rows(pr).slice(0,23),rows(v.original_provider_catalog));
eq("Safe accepted refs",[safe.qualified_receipt,safe.root_adoption],[pins.original_safe_receipt,pins.adoption]);
for(const k of ["module","source","object","imports"])eq("Safe original "+k,safe[k],v.original_safe_receipt[k]);
for(const x of c.sources){eq("current source "+x.module,H.ident(x.full_source_utf8),x.source_identity);eq("current driver "+x.module,H.ident(x.imported_audit_source_utf8),x.imported_audit_source_identity);}
const ctl=raw("original_controller");
for(const[n,w]of Object.entries(p.original_entry_invariant_functions)){eq("control witness hash "+n,H.ident(w.text),w.identity);eq("control witness unique "+n,ctl.split(w.text).length,2);}
eq("original blocker exact",ctl.includes('record_unentered(index, target, "UNENTERED_BLOCKED", blockers)\n            continue\n        check_target('),true);
for(const x of ["        check_target(index, target, lean, checker, env)\n","        run_cohort(lean, checker, env)\n","        await_root_bindings()\n"])eq("original call count "+x.trim(),ctl.split(x).length,2);
eq("await before cohort",ctl.indexOf("        await_root_bindings()\n")<ctl.indexOf("        run_cohort(lean, checker, env)\n"),true);
const term={};for(const n of ["run","jobs","artifacts"]){eq("terminal wrapper "+n,[v.terminal_metadata[n].isError,typeof v.terminal_metadata[n].structuredContent.content],[false,"string"]);term[n]=JSON.parse(v.terminal_metadata[n].structuredContent.content);}
eq("original run",[term.run.id,term.run.run_attempt,term.run.head_sha,term.run.head_branch,term.run.event,term.run.status,term.run.conclusion,term.run.workflow_id,term.run.path],[Number(p.original_run_id),1,p.original_head,"main","push","completed","failure",p.original_workflow_id,p.original_workflow_path]);
const j=term.jobs.jobs[0];eq("original job",[j.id,j.run_id,j.head_sha,j.name,j.status,j.conclusion,term.jobs.total_count,term.jobs.jobs.length],[p.original_job_id,Number(p.original_run_id),p.original_head,p.original_job_name,"completed","failure",1,1]);
eq("original artifacts",term.artifacts.total_count,10);eq("held artifact absent",term.artifacts.artifacts.every(a=>a.workflow_run.id===Number(p.original_run_id)&&a.workflow_run.head_sha===p.original_head&&!a.name.includes("-target004-")),true);
eq("summary source/status/vector",[sy.targets.map(x=>x.source.git_blob),sy.targets.map(x=>x.status),sy.targets.map(x=>x.invocations)],[oldids,p.original_terminal_statuses,[1,1,1,0]]);
eq("summary outcome projections",sy.targets.map(x=>Object.fromEntries(["module","source","status","invocations","original_entry"].map(k=>[k,x[k]]))),p.original_original_source_outcomes);
eq("adoption status/run",[ad.status,ad.run,ad.job,ad.head],["ONE_FULL_NATIVE_PASS_TWO_REJECTIONS_ONE_UNENTERED",Number(p.original_run_id),p.original_job_id,p.original_head]);
for(const[a,z]of [["frozen_manifest","original_manifest"],["controller","original_controller"],["actual_authority","original_actual_authority"],["terminal_metadata","terminal_metadata"],["original_summary","terminal_summary"]])eq("Root adoption "+a,ad[a],pins[z]);
eq("Root accepted/rejected",[ad.accepted_targets.map(x=>x.index),ad.rejected_targets.map(x=>x.index)],[[3],[1,2]]);
eq("Root held complete10",ad.held_target,co.Root_adoption_outcome);eq("held separate summary13",sy.targets[3],co.original_summary_record);
eq("Root ledger/summary unequal schemas",[Object.keys(ad.held_target).length,Object.keys(sy.targets[3]).length],[10,13]);
for(const[k,n]of ["original_gap_receipt","original_parent_receipt","original_safe_receipt"].entries()){
const r=v[n],sr=sy.targets[k];for(const field of ["module","source","status","original_entry"])eq("entered receipt "+n+" "+field,r[field],sr[field]);
eq("entered receipt qualification "+n,[r.verification_status,r.invocations,r.input_manifest,r.source_catalog,r.source_commit,r.accepted_provider_compiles,r.accepted_provider_replays],[sr.status,1,pins.original_manifest,pins.original_source_catalog,p.original_head,0,0]);
}
eq("receipt source dispositions",ad.rejected_targets.map(x=>x.receipt).concat(ad.accepted_targets.map(x=>x.receipt)),[pins.original_gap_receipt,pins.original_parent_receipt,pins.original_safe_receipt]);
const ra=raw("original_raw_admission"),begin=p.original_admission_begin,end=p.original_admission_end;
eq("original raw marker pair",[ra.split(begin).length,ra.split(end).length],[2,2]);eq("original raw parse",JSON.parse(ra.slice(ra.indexOf(begin)+begin.length,ra.indexOf(end)).trim()),adm);
eq("original admission count/schema",[Object.keys(adm).length,adm.entries.map(x=>x.source_git_blob),adm.schema,adm.repository,adm.run_id,adm.run_attempt,adm.head,adm.manifest],[7,oldids,p.original_admission_schema,"taco-jpg/p196-algorithm",p.original_run_id,1,p.original_head,pins.original_manifest]);
const r=ac.render_input;
eq("actual authority identity",[ac.manifest,ac.controller],[pins.original_manifest,pins.original_controller]);
for(const[k,n]of [["manifest","original_manifest"],["catalog","original_source_catalog"],["providers","original_provider_catalog"]])eq("render whole "+k,r[k],v[n]);
for(const[k,n]of [["manifest_utf8","original_manifest"],["catalog_utf8","original_source_catalog"],["provider_catalog_utf8","original_provider_catalog"]])eq("render exact text "+k,r[k],raw(n));
eq("render all successes",r.original_successes,ac.original_successes);eq("render parsed admission",ac.rendered.admission,adm);eq("render raw admission",ac.rendered.raw_admission,ra);
eq("render no actions",[ac.rendered.repository_mutations_performed,ac.rendered.native_processes_performed],[0,0]);
eq("actual run/job",[ac.run.id,r.run.id,ac.run.head_sha,r.run.head_sha,ac.jobs.jobs[0].id,r.jobs.jobs[0].id],[Number(p.original_run_id),Number(p.original_run_id),p.original_head,p.original_head,p.original_job_id,p.original_job_id]);
eq("actual probe/context",[r.probe.id,r.context.id,sy.audit_probe.carrier.artifact_id,sy.initial_context_carrier.artifact_id],[p.original_probe_artifact,p.original_context_artifact,p.original_probe_artifact,p.original_context_artifact]);
for(let k=0;k<4;k++){
const s=ac.original_successes[k],f=ac.rendered.files[k],e=adm.entries[k],t=oc.sources[k],bb=f.binding,a=s.arguments,re=s.original_response,cm=s.full_creation_commit,path=p.global_entry_prefix+"/"+oldids[k]+".json";
eq("create fields "+k,Object.keys(a).sort(),["repository_full_name","branch","path","message","content"].sort());
eq("create identity "+k,[s.tool,s.source_git_blob,a.repository_full_name,a.branch,a.path,f.path,f.target_index],["mcp__codex_apps__github_create_file",oldids[k],"taco-jpg/p196-algorithm","main",path,path,k+1]);
eq("create content "+k,a.content,f.content_utf8);eq("create parse "+k,JSON.parse(a.content),bb);eq("create hash "+k,H.ident(a.content),f.content_identity);
eq("create response "+k,[re.isError,Object.keys(re.structuredContent),re.structuredContent.commit_sha],[false,["commit_sha"],cm.sha]);
eq("create single-added "+k,[cm.parents.length,cm.files.length,cm.files[0].filename,cm.files[0].status,cm.files[0].sha,sy.root_bindings[oldids[k]]],[1,1,path,"added",f.content_identity.git_blob,cm.sha]);
eq("create admission request "+k,e.request,{repository_full_name:"taco-jpg/p196-algorithm",branch:"main",path,content_identity:f.content_identity,sha_argument_supplied:false});
eq("create admission response "+k,[e.source_git_blob,e.tool,e.response_disposition,e.response],[oldids[k],s.tool,"ORIGINAL_SUCCESS_RESULT_COLLECTED",re.structuredContent]);
const expected={schema:p.original_binding_schema,status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:"taco-jpg/p196-algorithm",branch:"main",run_id:p.original_run_id,run_attempt:1,head:p.original_head,workflow_id:p.original_workflow_id,workflow_path:p.original_workflow_path,job_id:p.original_job_id,job_name:p.original_job_name,owner_anchor:p.original_owner_anchor,claim_marker:p.original_claim_marker,manifest:pins.original_manifest,controller:pins.original_controller,source_catalog:pins.original_source_catalog,provider_catalog:pins.original_provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:p.original_probe_artifact,initial_context_artifact:p.original_context_artifact,direct_project_dependency_plan:bb.direct_project_dependency_plan,fresh_dependency_policy:om.fresh_dependency_policy,excluded_prior_sources:om.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
eq("all31 original fields "+k,bb,expected);
}
const cu=v.original_creation_custody_4,bb=v.original_binding_4,current=c.sources[2],old=oc.sources[3],sr=sy.targets[3];
eq("held zero mapping",[co.source.git_blob,co.original_target_index,co.current_target_index,co.original_status,co.original_native_entries,co.original_entry,sr.status,sr.invocations,sr.original_entry,sr.verification_status],[ids[2],4,3,"UNENTERED_BLOCKED",0,null,"UNENTERED_BLOCKED",0,null,null]);
eq("held blocker",sr.blocked_by,[c.sources[1].module]);eq("held blocker contract",sr.blocked_by,co.original_blocked_by);
eq("held pin/commit/custody",[ad.held_target.global_binding,ad.held_target.global_binding_commit,ad.held_target.global_binding_custody],[pins.original_binding_4,co.original_binding_commit,pins.original_creation_custody_4]);
for(const k of ["module","full_source_utf8","imports","exact_ordered_audit_names","imported_type_check_names","imported_audit_source_utf8","imported_audit_source_identity","verification_scope","proof_claim","source_review"])eq("held unchanged "+k,current[k],old[k]);
eq("held imported-name normalization",current.exact_ordered_imported_audit_names,old.exact_ordered_imported_audit_names.map(n=>n.split(".").at(-1)));eq("held type names",co.imported_type_names,current.full_imported_type_assertions.map(x=>x.name));eq("held driver",co.imported_type_driver,current.imported_audit_source_identity);
eq("held creation body",cu.arguments.content,raw("original_binding_4"));eq("held creation binding",cu.binding,bb);eq("held creation identity",cu.binding_identity,pins.original_binding_4);
eq("held creation exact original",ac.original_successes[3],Object.fromEntries(["tool","source_git_blob","arguments","original_response","full_creation_commit"].map(k=>[k,cu[k]])));
eq("held creation parent",[cu.original_response.structuredContent.commit_sha,cu.full_creation_commit.sha,cu.full_creation_commit.parents[0].sha],[co.original_binding_commit,co.original_binding_commit,cu.absence_head]);
eq("held full readback",[cu.full_file_readback.isError,cu.full_file_readback.structuredContent.content,cu.full_file_readback.structuredContent.sha],[false,cu.arguments.content,pins.original_binding_4.git_blob]);
eq("held whole commit wrapper",JSON.parse(cu.full_commit_response.structuredContent.content),cu.full_creation_commit);
eq("held original parents",bb.direct_project_dependency_plan,co.original_dependency_plan);
eq("held old parent order",co.original_dependency_plan.map(x=>[x.kind,x.source.git_blob,x.target_index]),[["PLANNED_EARLIER_FRESH_TARGET",oldids[2],3],["PLANNED_EARLIER_FRESH_TARGET",oldids[1],2]]);
eq("held copied Safe",co.current_dependency_plan[0],{kind:"COPIED_EXACT_PROVIDER",module:safe.module,source:safe.source,object:safe.object});
const plan=co.current_dependency_plan[1];eq("held fresh Bad",[plan.kind,plan.module,plan.source,plan.target_index,plan.ordered_audits,plan.required_status,plan.object_resolution],["PLANNED_EARLIER_FRESH_TARGET",c.sources[1].module,c.sources[1].source_identity,2,c.sources[1].exact_ordered_audit_names,"REQUIRE_FULL_PASS","CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"]);
const re=co.ancestor_repair,pd=v.parent_repair_delta,gd=v.gap_repair_delta,pp=v.parent_repair_peer,gp=v.gap_repair_peer;
for(const [n,a,z]of [["repair source",re.source,c.sources[1].source_identity],["repair old source",re.old_rejected_source,oc.sources[1].source_identity],["repair original failure",re.original_failed_receipt,pins.original_parent_receipt],["repair delta",re.delta,pins.parent_repair_delta],["repair peer",re.repair_peer,pins.parent_repair_peer],["Bad old identity",pd.old_identity,re.old_rejected_source],["Bad new identity",pd.new_identity,re.source],["Bad peer source",pp.source,re.source],["Bad peer delta",pp.delta,pins.parent_repair_delta],["Gap old",gd.old_source,oc.sources[0].source_identity],["Gap new",gd.new_source,c.sources[0].source_identity],["Gap peer",gp.source,c.sources[0].source_identity],["Gap peer delta",gp.delta,pins.gap_repair_delta]])eq(n,a,z);
eq("repair peer states",[pp.status,gp.status],["CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING","CLOSED_NARROW_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"]);
eq("old ten audits",re.retained_original_public_audits,oc.sources[1].exact_ordered_audit_names);eq("new eleven audits",c.sources[1].exact_ordered_audit_names,re.retained_original_public_audits.concat(re.added_public_audits));
eq("exact changed driver",[re.original_driver,re.current_driver,pd.driver.new_identity,pp.driver],[oc.sources[1].imported_audit_source_identity,c.sources[1].imported_audit_source_identity,c.sources[1].imported_audit_source_identity,c.sources[1].imported_audit_source_identity]);
for(const [k,edits,position]of [[1,pd.spans,"old_start"],[0,gd.operations,"start_utf16"]]){let s=oc.sources[k].full_source_utf8;for(const e of (k===0?edits:[...edits].sort((a,b)=>b[position]-a[position]))){eq("old exact delta span "+k+" "+e[position],s.slice(e[position],e[position]+e.before.length),e.before);s=s.slice(0,e[position])+e.after+s.slice(e[position]+e.before.length);}eq("complete delta "+k,s,c.sources[k].full_source_utf8);}
for(const [n,w]of Object.entries(i.iface.fixed_process_helpers))eq("four fixed process "+n,H.ident(w.text),w.identity);
return {schema:"P196_HELD_ATTACHMENT_ACTUAL_RECORD_CHECKS_V1",comparisons:out.length,failures:out.filter(x=>!x.passed).length,checks:out,qualification:"Pure JS actual-record joins only. No Python helper or assembled runtime execution."};
}
