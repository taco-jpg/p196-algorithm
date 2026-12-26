function verifyNineErrorSix39ControlDelta(F,U,G){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),clone=x=>JSON.parse(JSON.stringify(x)),pycanon=x=>stable(x).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const pin=s=>{const b=U.utf8encode(s),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const full=(name,file,expected)=>{const p=pin(file.content);C(name+"_bytes",p.bytes===expected.bytes);C(name+"_sha256",p.sha256===expected.sha256);C(name+"_git_blob",p.git_blob===(expected.git_blob||expected.git_blob_sha1)&&file.sha===p.git_blob);return p;};
 const J=k=>JSON.parse(F[k].content),before=J("old_scope"),scope=J("scope"),oc=J("old_contract"),contract=J("contract"),delta=J("delta"),peer=J("origin_peer"),baseline=J("baseline_review"),prep=J("preparation"),receipt=J("receipt"),lineage=J("lineage"),sd=J("source_delta"),failure=J("failure");
 C("exact_current_final_review_target",F.config.ref==="d49ffa44d2c4928bbda26e1acb601d924c393ff0");
 C("exact_retired_baseline",F.config.baseline==="afc27851b4b6817f6a1413e0014532c812f9d275"&&delta.baseline_commit===F.config.baseline);
 C("final_commit_parent_is_published_core",F.currentGit.parents.length===1&&F.currentGit.parents[0].sha==="78ab4a2fd413e60b73e1cadbc4c32689a3c67571");
 C("fixed_current_descriptor",contract.target_descriptor_sha256==="e9f58026dca5530e5e84b5e2d190b317b06c7f0a9f5d8be2d321c444a3b5caa9");
 C("descriptor_derived_from_actual_current_targets",pin(pycanon(scope.targets)).sha256===contract.target_descriptor_sha256);
 C("baseline_descriptor_derived_from_actual_retired_targets",pin(pycanon(before.targets)).sha256===baseline.target_descriptor_sha256);
 for(const [name,old,newer,d]of[["controller",F.old_controller,F.controller,delta.controller],["scope",F.old_scope,F.scope,delta.scope],["contract",F.old_contract,F.contract,delta.review_contract]]){full(name+"_baseline",old,d.baseline);full(name+"_current",newer,d.current);}
 C("exact_three_controller_constant_substitutions",delta.controller.patches.length===3);
 let changed=F.old_controller.content;
 for(const [i,p]of delta.controller.patches.entries()){C("controller_unique_original_"+i,changed.split(p.before).length===2);C("controller_patch_before_first_function_"+i,changed.indexOf(p.before)>=0&&changed.indexOf(p.before)<changed.indexOf("\ndef sha("));changed=changed.replace(p.before,p.after);}
 C("controller_complete_forward_bytes",changed===F.controller.content);
 for(const [i,p]of [...delta.controller.patches].reverse().entries()){C("controller_unique_revised_"+i,changed.split(p.after).length===2);changed=changed.replace(p.after,p.before);}
 C("controller_complete_inverse_bytes",changed===F.old_controller.content);
 C("controller_descriptor_constant_is_exact",delta.controller.patches[0].after==='TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"');
 const array=(s,name,next)=>JSON.parse(s.slice(s.indexOf(name+"=")+name.length+1,s.indexOf("\n"+next+"=")).trim());
 for(const [name,next,added]of[
  ["CONTROL_FILES","EXECUTABLE_INPUT_FILES",["reviews/Incoming.NineError.COMBINED_REVIEW.json","NINE_ERROR_LINEAGE.json","NINE_ERROR_SOURCE_DELTA.json","NINE_ERROR_CONTROL_DELTA.json","NINE_ERROR_FUNCTION_BINDINGS.json","NINE_ERROR_AUTHOR_CHECKS.json","NINE_ERROR_PREPARATION.json"]],
  ["EXECUTABLE_INPUT_FILES","FREEZE_FIELDS",["reviews/Incoming.NineError.COMBINED_REVIEW.json","NINE_ERROR_LINEAGE.json"]]]){
  const a=array(F.old_controller.content,name,next),b=array(F.controller.content,name,next);
  C(name+"_exact_append_only_changes",eq(b,a.concat(added)));
 }
 const mutate=(v,p,forward,label,index)=>{
  let node=v;for(const key of p.path.slice(0,-1))node=node[key];const key=p.path[p.path.length-1],has=Object.prototype.hasOwnProperty.call(node,key);
  const existedBefore=p.op!=="add",existedAfter=p.op!=="remove",present=forward?existedBefore:existedAfter,wanted=forward?p.before:p.after;
  C(label+"_patch_precondition_"+index,has===present&&(!present||eq(node[key],wanted)));
  const nextPresent=forward?existedAfter:existedBefore,value=forward?p.after:p.before;if(nextPresent)node[key]=clone(value);else delete node[key];
 };
 for(const [name,a,b,patches,count,oldFile,newFile]of[["scope",before,scope,delta.scope.patches,18,F.old_scope,F.scope],["contract",oc,contract,delta.review_contract.patches,9,F.old_contract,F.contract]]){
  C(name+"_exact_patch_count",patches.length===count);let v=clone(a);patches.forEach((p,i)=>mutate(v,p,true,name+"_forward",i));C(name+"_complete_forward_object",eq(v,b));C(name+"_complete_forward_bytes",JSON.stringify(v,null,2)+"\n"===newFile.content);
  [...patches].reverse().forEach((p,i)=>mutate(v,p,false,name+"_inverse",i));C(name+"_complete_inverse_object",eq(v,a));C(name+"_complete_inverse_bytes",JSON.stringify(v,null,2)+"\n"===oldFile.content);
 }
 const allowedScope=new Set(["status","source_commit","activation_base","root_control_review","independent_control_review","targets.0.source_origin_commit","targets.0.source_origin_path","targets.0.source_bytes","targets.0.source_sha256","targets.0.source_git_blob","targets.0.audit_origin_commit","targets.0.audit_origin_path","targets.0.original_source_review.commit","targets.0.original_source_review.path","targets.0.original_source_review.local_file","targets.0.original_source_review.bytes","targets.0.original_source_review.sha256","targets.0.original_source_review.git_blob"]);
 C("scope_only_permitted_target_zero_and_freeze_changes",delta.scope.patches.every(p=>allowedScope.has(p.path.join(".")))&&new Set(delta.scope.patches.map(p=>p.path.join("."))).size===18);
 const regions=s=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return m.map((x,i)=>({name:x[1],text:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}));};
 const ar=regions(F.old_controller.content),br=regions(F.controller.content);
 C("all_27_runtime_regions_present",ar.length===27&&eq(ar.map(x=>x.name),br.map(x=>x.name)));
 for(let i=0;i<ar.length;i++)C("unchanged_runtime_region_"+ar[i].name,ar[i].text===br[i].text);
 C("whole_executable_suffix_unchanged",F.old_controller.content.slice(F.old_controller.content.indexOf("\ndef sha("))===F.controller.content.slice(F.controller.content.indexOf("\ndef sha(")));
 const am=ar.find(x=>x.name==="NativeGate").text,bm=br.find(x=>x.name==="NativeGate").text;
 const names=s=>[...s.matchAll(/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(x=>x[1]);
 C("all_seven_native_methods_unchanged",names(am).length===7&&eq(names(am),names(bm))&&am===bm);
 const nested=s=>[...s.matchAll(/^ {8,}def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(x=>x[1]);
 C("both_nested_signal_closures_unchanged",eq(nested(am),["kill_group","interrupt"])&&eq(nested(am),nested(bm))&&am===bm);
 for(const [role,b]of Object.entries(contract.roles)){
  const current=role==="controller"?F.controller:F.currentRoles[role],old=F.oldRoles[role];full("current_role_"+role,current,b);full("retired_role_"+role,old,baseline[role]);
  if(role!=="controller"){C("unchanged_role_all_bytes_"+role,current.content===old.content);C("unchanged_contract_role_"+role,eq(b,oc.roles[role]));}
 }
 C("baseline_genuine_211_check_review",baseline.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&baseline.reviewed_commit==="aba57f9864595c4f3c2ceaf369b6af02eac2268d"&&baseline.checks_passed===211&&baseline.checks_failed===0&&baseline.blockers.length===0);
 C("baseline_review_binding_is_authentic",pin(F.baseline_review.content).sha256==="84ae9da1fff4fb040c685721c31a15922b76fc6f87f02937cbfe9909f4550d16"&&F.baseline_review.sha==="d28dcf0f8ed30098da23d33b84d3102841ba4f78");
 C("fixed_counts_6_39_18_15",scope.new_module_count===6&&scope.new_endpoint_count===39&&scope.new_native_stages===18&&scope.old_module_count===15);
 C("same_six_modules",eq(scope.targets.map(x=>x.module),before.targets.map(x=>x.module)));
 C("same_all39_endpoints",eq(scope.targets.flatMap(x=>x.endpoints),before.targets.flatMap(x=>x.endpoints))&&scope.targets.flatMap(x=>x.endpoints).length===39);
 for(let i=1;i<6;i++)C("complete_unchanged_target_"+i,eq(scope.targets[i],before.targets[i]));
 for(const field of ["imports","endpoints","source_axiom_commands","audit_axiom_commands","explicit_imported_types","source_or_audit_edited"])C("incoming_unchanged_"+field,eq(scope.targets[0][field],before.targets[0][field]));
 C("same_exact_phase_schedule",eq(scope.phase_schedule,before.phase_schedule)&&scope.phase_schedule.length===6&&scope.phase_schedule.every(x=>eq(x.stages,["compile","replay","audit"])));
 C("scope_unfrozen",scope.status==="UNFROZEN");
 for(const field of ["source_commit","activation_base","root_control_review","independent_control_review"])C("scope_unset_"+field,scope[field]===null);
 for(const field of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","accepted_dependency_native_calls"])C("zero_"+field,scope[field]===0);
 C("same_resource_flags_and_checkers",F.controller.content.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&F.controller.content.includes("CAP=8*1024**3\nBUDGET=1200")&&F.controller.content.match(/^VERIFIER_SHA=.*$/m)[0]===F.old_controller.content.match(/^VERIFIER_SHA=.*$/m)[0]);
 C("unchanged_all_input_pins",F.controller.content.slice(F.controller.content.indexOf("INPUT_PINS="),F.controller.content.indexOf("\nCONTROL_PATHS="))===F.old_controller.content.slice(F.old_controller.content.indexOf("INPUT_PINS="),F.old_controller.content.indexOf("\nCONTROL_PATHS=")));
 C("standard_contract_schema_status",contract.required_schema==="p196-width21-incoming-classification-counterexample-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 C("same_seven_required_true_fields",eq(contract.required_true,oc.required_true)&&contract.required_true.length===7);
 const target=scope.targets[0],p=target.original_source_review;
 full("genuine_source_peer",F.origin_peer,p);full("local_genuine_source_peer",F.local_peer,p);C("peer_origin_local_complete_equality",F.origin_peer.content===F.local_peer.content);
 C("exact_d940_current_source",target.source_origin_commit==="d940dc7c5c6dc862efca64196a1523db359c00ff"&&peer.reviewed_commit===target.source_origin_commit);
 C("exact_f4d1_genuine_current_source_review",p.commit==="f4d1d5ba30f7953606fa60dd5845ad5556d68fc5");
 C("genuine_peer_schema_status_and_no_blocker",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_failed===0&&peer.blockers.length===0&&peer.native_acceptance===false);
 C("genuine_peer_module_endpoints",peer.module===target.module&&eq(peer.endpoints,target.endpoints));
 for(const [role,origin,local]of[["source",F.origin_source,F.local_source],["audit",F.origin_audit,F.local_audit]]){
  full("origin_"+role,origin,peer[role]);full("local_"+role,local,peer[role]);C(role+"_origin_and_gate_exact",origin.content===local.content);C(role+"_peer_matches_scope",peer[role].commit===target[role+"_origin_commit"]&&peer[role].path===target[role+"_origin_path"]&&peer[role].bytes===target[role+"_bytes"]&&peer[role].sha256===target[role+"_sha256"]&&peer[role].git_blob_sha1===target[role+"_git_blob"]);
 }
 C("full_audit_preserved",target.audit_bytes===before.targets[0].audit_bytes&&target.audit_sha256===before.targets[0].audit_sha256&&target.audit_git_blob===before.targets[0].audit_git_blob);
 const publicMap=s=>{const map={};for(const m of s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))map[target.module+"."+m[1]]=s.slice(m.index+m[0].length,s.indexOf(":=",m.index)).trim();return map;};
 const publicTypes=publicMap(F.origin_source.content),oldPublic=publicMap(F.baseline_source.content),expanded={};
 const examples=[...F.origin_audit.content.matchAll(/^example\b/gm)];for(let i=0;i<examples.length;i++)expanded[target.endpoints[i]]=F.origin_audit.content.slice(examples[i].index+examples[i][0].length,F.origin_audit.content.indexOf(":=",examples[i].index)).trim();
 C("exact20_public_types_and_full_examples",Object.keys(publicTypes).length===20&&examples.length===20&&eq(publicTypes,oldPublic)&&eq(publicTypes,expanded)&&eq(publicTypes,peer.full_public_types)&&eq(expanded,peer.full_expanded_types)&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
 const decls=s=>{const m=[...s.matchAll(/^(private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)\b/gm)];return m.map((x,i)=>({name:x[2],private:!!x[1],text:s.slice(x.index,i+1<m.length?m[i+1].index:s.indexOf("\n#print axioms",x.index)>=0?s.indexOf("\n#print axioms",x.index):s.length)}));};
 const ad=decls(F.baseline_source.content),bd=decls(F.origin_source.content),bmapping=Object.fromEntries(bd.map(x=>[x.name,x]));
 for(const item of ad.filter(x=>!x.private))C("unchanged_complete_public_body_"+item.name,item.text===bmapping[item.name]?.text);
 C("source_imports_unchanged",eq(F.baseline_source.content.match(/^import .+$/gm),F.origin_source.content.match(/^import .+$/gm)));
 C("source_options_unchanged",eq(F.baseline_source.content.match(/^set_option .+$/gm),F.origin_source.content.match(/^set_option .+$/gm)));
 C("source_axiom_queries_unchanged",eq(F.baseline_source.content.match(/^#print axioms .+$/gm),F.origin_source.content.match(/^#print axioms .+$/gm)));
 let s=F.baseline_source.content;C("actual_twelve_private_source_substitutions",sd.patches.length===12);
 for(const [i,p]of sd.patches.entries()){C("source_delta_forward_site_"+i,s.slice(p.offset_before,p.offset_before+p.before.length)===p.before);s=s.slice(0,p.offset_before)+p.after+s.slice(p.offset_before+p.before.length);}
 C("full_source_delta_forward",s===F.origin_source.content);
 for(const [i,p]of [...sd.patches].reverse().entries()){C("source_delta_inverse_site_"+i,s.slice(p.offset_before,p.offset_before+p.after.length)===p.after);s=s.slice(0,p.offset_before)+p.before+s.slice(p.offset_before+p.after.length);}
 C("full_source_delta_inverse",s===F.baseline_source.content);
 C("current_source_no_holes_or_unsafe_axioms",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(F.origin_source.content));
 C("actual_source_uses_core_contradiction_spelling",F.origin_source.content.includes("apply Decidable.byContradiction")&&!/\bby_contra\b/.test(F.origin_source.content));
 C("published_original_failure_correct_identity",failure.run_id===51883796027&&failure.job_id===160409136855&&failure.status==="ORIGINAL_FAILURE_NO_ACCEPTANCE"&&failure.transcript_review.accepted_module_count===0);
 C("failure_bound_without_original_request",contract.latest_original_failure.commit===F.config.baseline&&contract.latest_original_failure.original_log_refetched===false&&contract.latest_original_failure.accepted_targets===0);
 C("readiness_honest_no_native_claim",prep.proof_status.native_acceptance===false&&prep.proof_status.performance_claim===null&&peer.performance_claim===null);
 C("exact_git_diff_four_modified_eight_added",F.compare.files.length===12&&F.compare.files.filter(x=>x.status==="modified").length===4&&F.compare.files.filter(x=>x.status==="added").length===8);
 C("git_diff_only_checkpoint_files",F.compare.files.every(x=>x.filename.startsWith(F.config.prefix+"/")));
 C("no_active_workflow_added",!F.workflows.some(x=>x.path===".github/workflows/research-serotine95-head312-fourth.yml")&&F.compare.files.every(x=>!x.filename.startsWith(".github/workflows/")));
 C("actual_retired_baseline_ancestry",F.compare.status==="ahead"&&F.compare.total_commits===2&&F.compare.base_commit.sha===F.config.baseline);
 for(const [role,item]of Object.entries(contract.roles))if(role!=="controller")C("git_diff_preserves_role_"+role,!F.compare.files.some(x=>x.filename===item.path));
 C("source_review_lineage_consistent",eq(lineage.current_source_review,p)&&eq(contract.nine_error_source_review,p)&&eq(prep.genuine_current_source_review,p));
 C("source_descriptor_manifest_consistent",prep.target_descriptor_sha256===contract.target_descriptor_sha256&&receipt.target_descriptor_sha256===contract.target_descriptor_sha256);
 return{schema:"p196-independent-six39-nine-error-control-checks-v1",status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewed_commit:F.config.ref,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,executable_regions:ar.map(x=>({name:x.name,...pin(x.text),unchanged:true})),complete_executable_suffix_unchanged:true,source_math_reproofs:0,native_calls:0,original_log_requests:0,original_artifact_requests:0};
}
