"use strict";
function verifyScalarSix39ControlDelta(F,U,G){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:pass===true});};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),clone=x=>JSON.parse(JSON.stringify(x)),pycanon=x=>stable(x).replace(/[\u0080-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const pin=s=>{const b=U.utf8encode(s),h=G.gitCreate(b.length);G.update(h,b);return {bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const full=(name,f,p)=>{const q=pin(f.content);C(name+"_full_bytes",q.bytes===p.bytes);C(name+"_sha256",q.sha256===p.sha256);C(name+"_git_blob",q.git_blob===(p.git_blob||p.git_blob_sha1)&&f.sha===q.git_blob);return q;};
 const J=k=>JSON.parse(F[k].content),old=J("old_scope"),now=J("scope"),oc=J("old_contract"),nc=J("contract"),D=J("delta"),peer=J("origin_peer"),baseline=J("baseline_root_review"),root=J("rootreview"),P=F.config.prefix,comp=F.compare;
 C("actual_reviewed_commit",F.config.ref==="aba57f9864595c4f3c2ceaf369b6af02eac2268d");
 C("actual_baseline_commit",F.config.baseline==="99ca237f22d3e1ff6a1dfc9b647dc95c3d0c5805"&&D.baseline_commit===F.config.baseline);
 C("fixed_descriptor",nc.target_descriptor_sha256===F.config.expected_descriptor_sha256&&F.config.expected_descriptor_sha256==="5136fbe601db6269b1c8712f5c13f2337b22b144a9bd1551f54ad42e9f2121f6");
 for(const [name,b,a,d]of[["controller",F.old_controller,F.new_controller,D.controller],["scope",F.old_scope,F.scope,D.scope],["contract",F.old_contract,F.contract,D.review_contract]]){full(name+"_baseline",b,d.baseline);full(name+"_current",a,d.current);}
 C("exact_three_controller_substitutions",D.controller.patches.length===3);
 let patched=F.old_controller.content;
 for(let i=0;i<D.controller.patches.length;i++){
  const p=D.controller.patches[i],n=patched.split(p.before).length-1;
  C("controller_unique_before_"+i,n===1);C("controller_change_before_first_function_"+i,patched.indexOf(p.before)>=0&&patched.indexOf(p.before)<patched.indexOf("\ndef sha("));
  patched=patched.replace(p.before,p.after);
 }
 C("controller_complete_forward",patched===F.new_controller.content);
 for(let i=D.controller.patches.length-1;i>=0;i--){const p=D.controller.patches[i];C("controller_unique_after_"+i,patched.split(p.after).length-1===1);patched=patched.replace(p.after,p.before);}
 C("controller_complete_inverse",patched===F.old_controller.content);
 C("controller_only_fixed_descriptor_and_file_lists",D.controller.patches[0].before.startsWith("TARGET_DESCRIPTOR_SHA=")&&D.controller.patches[0].after==='TARGET_DESCRIPTOR_SHA="'+nc.target_descriptor_sha256+'"'&&D.controller.patches[1].after.includes("SCALAR_CONTEXT_CONTROL_DELTA.json")&&D.controller.patches[1].after.endsWith("EXECUTABLE_INPUT_FILES=")&&D.controller.patches[2].after.endsWith("FREEZE_FIELDS="));
 const mutate=(obj,p,forward,label,index)=>{
  let node=obj;for(const key of p.path.slice(0,-1))node=node[key];
  const key=p.path[p.path.length-1],had=Object.prototype.hasOwnProperty.call(node,key),present=forward?p.before_present:p.after_present,value=forward?p.before:p.after;
  C(label+"_patch_precondition_"+index,had===present&&(!present||eq(node[key],value)));
  const nextPresent=forward?p.after_present:p.before_present,next=forward?p.after:p.before;
  if(nextPresent)node[key]=clone(next);else delete node[key];
 };
 for(const [label,b,a,delta,n]of[["scope",old,now,D.scope,13],["contract",oc,nc,D.review_contract,8]]){
  C(label+"_exact_patch_count",delta.patches.length===n);let v=clone(b);
  delta.patches.forEach((p,i)=>mutate(v,p,true,label+"_forward",i));
  C(label+"_complete_forward_object",eq(v,a));C(label+"_complete_forward_bytes",JSON.stringify(v,null,2)+"\n"===F[label==="scope"?"scope":"contract"].content);
  delta.patches.slice().reverse().forEach((p,i)=>mutate(v,p,false,label+"_inverse",i));
  C(label+"_complete_inverse_object",eq(v,b));C(label+"_complete_inverse_bytes",JSON.stringify(v,null,2)+"\n"===F[label==="scope"?"old_scope":"old_contract"].content);
 }
 C("scope_changes_only_target_zero_origin_and_review",D.scope.patches.every(p=>p.path[0]==="targets"&&p.path[1]===0&&["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","audit_origin_commit","audit_origin_path","original_source_review"].includes(p.path[2])));
 const suffix=s=>s.slice(s.indexOf("\ndef sha(")+1);
 C("complete_executable_suffix_unchanged",suffix(F.old_controller.content)===suffix(F.new_controller.content));
 const regions=s=>{const matches=[...s.matchAll(/^(def|class) ([A-Za-z_][A-Za-z_0-9]*)\b/gm)];return matches.map((m,i)=>({name:m[2],kind:m[1],text:s.slice(m.index,i+1<matches.length?matches[i+1].index:s.length)}));};
 const before=regions(F.old_controller.content),after=regions(F.new_controller.content),regionsOut=[];
 C("exact_27_complete_regions",before.length===27&&after.length===27);
 for(let i=0;i<before.length;i++){const b=before[i],a=after[i];C("complete_executable_region_"+b.name,!!a&&b.name===a.name&&b.kind===a.kind&&b.text===a.text);regionsOut.push({name:b.name,kind:b.kind,baseline:pin(b.text),current:pin(a.text),identical:b.text===a.text});}
 const count=(s,re)=>[...s.matchAll(re)].length;
 C("all_seven_methods_preserved",count(F.old_controller.content,/^    def /gm)===7&&count(F.new_controller.content,/^    def /gm)===7);
 C("both_nested_closures_preserved",count(F.old_controller.content,/^        def /gm)===2&&count(F.new_controller.content,/^        def /gm)===2);
 C("complete_workflow_byte_identity",F.new_workflow.content===F.old_workflow.content&&F.new_workflow.sha===F.old_workflow.sha);
 full("workflow_current",F.new_workflow,nc.roles.workflow);
 C("all_five_other_target_descriptors_unchanged",eq(old.targets.slice(1),now.targets.slice(1)));
 C("full_six_39_18_15_scope",now.targets.length===6&&now.targets.reduce((n,t)=>n+t.endpoints.length,0)===39&&now.new_module_count===6&&now.new_endpoint_count===39&&now.new_native_stages===18&&now.old_module_count===15);
 C("native_schedule_unchanged",eq(old.phase_schedule,now.phase_schedule)&&eq(now.phase_schedule,now.targets.map(t=>({module:t.module,stages:["compile","replay","audit"]}))));
 C("zero_old_native_calls",now.old_builds===0&&now.old_replays===0&&now.accepted_dependency_native_calls===0&&now.new_tool_builds===0&&now.new_trace_files===0&&now.new_ledger_entries===0&&now.canonical_verifier_invoked===false);
 C("no_armed_review_fields",now.status==="UNFROZEN"&&now.source_commit===null&&now.activation_base===null&&now.root_control_review===null&&now.independent_control_review===null&&nc.root_control_review===null&&nc.independent_control_review===null);
 C("descriptor_hash_recomputed",U.sha256(U.utf8encode(pycanon(now.targets)))===nc.target_descriptor_sha256);
 C("unchanged_original_required_flags",eq(oc.required_true,nc.required_true)&&nc.required_true.length===7&&nc.required_true.every(k=>baseline[k]===true));
 const rp=root.reused_original_control_review;
 full("genuine_baseline_control_review",F.baseline_root_review,rp);
 C("genuine_baseline_control_review_scope",baseline.schema===nc.required_schema&&baseline.status===nc.required_status&&baseline.reviewed_commit===F.config.baseline&&baseline.blockers.length===0&&baseline.checks_failed===0&&baseline.target_descriptor_sha256===oc.target_descriptor_sha256);
 C("baseline_controller_binding_matches_actual",eq(baseline.controller,oc.roles.controller));
 for(const [role,p]of Object.entries(nc.roles)){
  const f=role==="controller"?F.new_controller:role==="workflow"?F.new_workflow:F["role_"+role];
  full("current_role_"+role,f,p);
  if(role!=="controller"){C("prior_role_unchanged_"+role,eq(p,oc.roles[role])&&eq(p,baseline[role]));C("role_not_in_actual_git_delta_"+role,!comp.files.some(x=>x.filename===p.path));}
 }
 const target=now.targets[0],sourceExpected={bytes:target.source_bytes,sha256:target.source_sha256,git_blob:target.source_git_blob},auditExpected={bytes:target.audit_bytes,sha256:target.audit_sha256,git_blob:target.audit_git_blob};
 C("exact_dcb2_source_origin",target.source_origin_commit==="dcb2cd8f039407d5f39462d9a982244832244d2a"&&target.source_origin_path==="research/checkpoints/serotine95-incoming20-scalar-context-repair/sources/OuterSevenFourNineNineNineSixthProfile.lean.txt");
 full("source_copy",F.new_source,sourceExpected);full("source_origin",F.origin_source,sourceExpected);C("complete_source_graft",F.new_source.content===F.origin_source.content);
 full("audit_copy",F.new_audit,auditExpected);full("audit_origin",F.origin_audit,auditExpected);C("full_audit_unchanged",F.new_audit.content===F.origin_audit.content&&F.new_audit.content===F.old_audit.content);
 C("genuine_source_review_locator",target.original_source_review.commit==="8f012d8d32d29079e0b873887f127d82779f81e5"&&eq(target.original_source_review,nc.scalar_context_source_review));
 full("source_peer_copy",F.new_peer,target.original_source_review);full("source_peer_origin",F.origin_peer,target.original_source_review);C("complete_genuine_peer_graft",F.new_peer.content===F.origin_peer.content);
 C("genuine_peer_status_and_independence",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===target.source_origin_commit&&peer.independent_of_source_author===true&&peer.checks_failed===0&&peer.blockers.length===0&&peer.native_acceptance===false);
 C("genuine_peer_exact_module_endpoints",peer.module===target.module&&eq(peer.endpoints,target.endpoints)&&target.endpoints.length===20&&Object.keys(peer.full_public_types).length===20&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
 C("genuine_peer_source_audit_pins",["bytes","sha256"].every(k=>peer.source[k]===sourceExpected[k]&&peer.audit[k]===auditExpected[k])&&peer.source.git_blob_sha1===sourceExpected.git_blob&&peer.audit.git_blob_sha1===auditExpected.git_blob);
 const sp=D.source_delta.copied_verbatim_from;
 full("source_delta_copy",F.new_source_delta,sp);full("source_delta_origin",F.origin_source_delta,sp);C("exact_source_delta_graft",F.new_source_delta.content===F.origin_source_delta.content);
 const sourceDelta=J("new_source_delta");
 C("source_delta_exact_reviewed_pair",sourceDelta.source_pair===target.source_origin_commit&&sourceDelta.baseline_pair===nc.baseline_preparation.source_pair&&peer.whole_source_delta.source_pair===sourceDelta.source_pair&&peer.whole_source_delta.baseline_pair===sourceDelta.baseline_pair);
 C("source_api_scope_preserved_by_genuine_review",peer.whole_source_delta.unchanged_public_bodies_and_types===20&&peer.whole_source_delta.unchanged_original_declarations===113&&peer.whole_source_delta.new_private_helpers===9&&peer.whole_source_delta.changed_private_proof_bodies===2&&peer.whole_source_delta.previous_row_abstraction_retained===true&&peer.whole_source_delta.unchanged_audit===true&&peer.whole_source_delta.unchanged_imports_and_options===true);
 C("complete_two_commit_lineage",comp.base_commit.sha===F.config.baseline&&comp.ahead_by===2&&comp.behind_by===0&&comp.total_commits===2&&eq(comp.commits.map(x=>x.sha),[F.config.source_control_commit,F.config.ref])&&eq(comp.commits[0].parents.map(x=>x.sha),[F.config.baseline])&&eq(comp.commits[1].parents.map(x=>x.sha),[F.config.source_control_commit]));
 const expectedChanged=["CONTROL_REVIEW_CONTRACT.json","SCALAR_CONTEXT_AUTHOR_CHECKS.json","SCALAR_CONTEXT_CONTROL_DELTA.json","SCALAR_CONTEXT_FUNCTION_BINDINGS.json","SCALAR_CONTEXT_LINEAGE.json","SCALAR_CONTEXT_PREPARATION.json","SCALAR_CONTEXT_READBACK_RECEIPT.json","SCALAR_CONTEXT_SOURCE_DELTA.json","prepare_head312_fourth_gate.py","reviews/Incoming.ScalarContext.COMBINED_REVIEW.json","scope.json","sources/OuterSevenFourNineNineNineSixthProfile.lean.txt"].map(p=>P+"/"+p).sort();
 C("exact_twelve_path_git_diff",comp.files.length===12&&eq(comp.files.map(x=>x.filename).sort(),expectedChanged));
 C("no_active_workflow_or_unrelated_mutation",comp.files.every(x=>x.filename.startsWith(P+"/")&&!x.filename.startsWith(".github/")&&["added","modified"].includes(x.status)));
 const byPath=Object.fromEntries(comp.files.map(x=>[x.filename,x]));C("actual_changed_source_control_blobs",byPath[nc.roles.controller.path].sha===F.new_controller.sha&&byPath[P+"/scope.json"].sha===F.scope.sha&&byPath[P+"/CONTROL_REVIEW_CONTRACT.json"].sha===F.contract.sha&&byPath[target.source_path].sha===F.new_source.sha&&byPath[P+"/"+target.original_source_review.local_file].sha===F.new_peer.sha);
 const closure=J("role_project_closure");
 C("same_fifteen_original_restorations",closure.old_module_count===15&&closure.old_modules.length===15&&closure.native_reexecution_of_old===0&&closure.project_order.length===21);
 C("same_new_import_graph",eq(closure.new_modules,now.targets.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]]))))&&closure.unselected_dependencies.length===0);
 C("same_strict_limits",F.new_controller.content.includes("BUDGET=1200")&&F.new_controller.content.includes("8*1024**3")&&F.new_controller.content.includes('"-j1"')&&F.new_controller.content.includes('"-DwarningAsError=true"')&&F.new_workflow.content.includes("taskset -c")&&F.new_workflow.content.includes("ulimit -v 8388608")&&F.new_workflow.content.includes("timeout --signal=TERM --kill-after=10s 1200"));
 const lineage=J("lineage");C("honest_native_performance_boundary",lineage.native_acceptance===false&&lineage.memory_success_claim===false&&lineage.status==="UNFROZEN_INACTIVE_PREPARATION"&&peer.native_acceptance===false&&peer.native_calls===0);
 C("actual_marker_interval_retained",nc.original_marker_diagnostic.run_id===51879562009&&nc.original_marker_diagnostic.ordinal===78&&nc.original_marker_diagnostic.measured_declaration==="center_sixteen_scalar_impossible"&&nc.original_marker_diagnostic.object===null&&nc.original_marker_diagnostic.source_performance_pending===true);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-six39-scalar-independent-control-checks-v1",status:failed.length?"FAILED":"PASS",reviewed_commit:F.config.ref,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name),executable_regions:regionsOut,source_pins:Object.fromEntries(Object.entries(F).filter(([k,v])=>v&&typeof v.content==="string").map(([k,v])=>[k,{...pin(v.content),api_git_blob:v.sha}])),original_artifact_payload_requests:0,original_job_log_requests:0,native_commands:0};
}