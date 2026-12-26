function verifyOldestInitialWidthControls(F, digestText) {
  const checks=[],C=(name,pass,evidence)=>checks.push({name,pass:pass===true,...(evidence===undefined?{}:{evidence})});
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const same=(a,b)=>stable(a)===stable(b),J=k=>JSON.parse(F[k].content);
  const canon=x=>stable(x).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const full=(name,f,p)=>{const q=digestText(f.content);C(name,q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob||p.git_blob_sha1)&&f.sha===q.git_blob,q);return q;};
  const diff=(a,b,path=[])=>{
    if(same(a,b))return[];
    if(a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return[{path,before:a,after:b}];
    return[...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>diff(a[k],b[k],path.concat(k)));
  };
  const before=J("old_scope"),scope=J("scope"),bc=J("old_contract"),contract=J("contract"),
    prior=J("prior_peer"),rootPrior=J("prior_root"),peer=J("source_peer"),failure=J("failure");
  C("fixed_retired_baseline",F.config.baseline==="da59e5d810be6f109bf929aa6209872e46b590d9");
  full("genuine_314_check_baseline_report",F.prior_peer,before.independent_control_review);
  full("genuine_104_check_baseline_root_report",F.prior_root,before.root_control_review);
  C("genuine_baseline_status_and_target",prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&prior.checks_passed===314&&
    prior.checks_failed===0&&prior.blockers.length===0&&prior.reviewed_commit==="5da0cff0044017faef76cd49385b83a3e2adb1bd");
  C("genuine_root_baseline_status_and_target",rootPrior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&rootPrior.checks_passed===104&&
    rootPrior.checks_failed===0&&rootPrior.blockers.length===0&&rootPrior.reviewed_commit===prior.reviewed_commit);
  full("retired_controller_matches_both_prior_reviews",F.old_controller,prior.controller);
  C("both_baseline_controller_bindings_agree",same(prior.controller,rootPrior.controller)&&same(prior.controller,bc.roles.controller));
  const oldDescriptor=bc.target_descriptor_sha256,newDescriptor=contract.target_descriptor_sha256;
  C("baseline_descriptor_is_actual_targets",digestText(canon(before.targets)).sha256===oldDescriptor&&oldDescriptor===prior.target_descriptor_sha256);
  C("new_descriptor_is_actual_targets",digestText(canon(scope.targets)).sha256===newDescriptor);
  C("new_descriptor_matches_independent_expected_value",newDescriptor==="9911877f8a33f4f3ee6e55c7544c0c203f9b9d4295d86b514d00dce2a6afd41d");
  const a='TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"',b='TARGET_DESCRIPTOR_SHA="'+newDescriptor+'"';
  C("one_unique_controller_substitution",F.old_controller.content.split(a).length===2&&F.controller.content.split(b).length===2);
  C("entire_controller_forward_identity",F.old_controller.content.replace(a,b)===F.controller.content);
  C("entire_controller_inverse_identity",F.controller.content.replace(b,a)===F.old_controller.content);
  C("controller_matches_expected_full_pin",digestText(F.controller.content).sha256==="afe0081b1844a217532998b16d2c7474ec82a593626067ab290fe174216d9f58"&&F.controller.sha==="4d6cf386de5e3a6a06962f8c1a6e698cd67519b9");
  const regions=s=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return m.map((x,i)=>({name:x[1],text:s.slice(x.index,m[i+1]?.index??s.length)}));};
  const oldRegions=regions(F.old_controller.content),newRegions=regions(F.controller.content);
  C("all_26_runtime_regions_present",oldRegions.length===26&&same(oldRegions.map(x=>x.name),newRegions.map(x=>x.name)));
  oldRegions.forEach((x,i)=>C("unchanged_runtime_region_"+x.name,x.text===newRegions[i]?.text));
  C("whole_runtime_suffix_unchanged",F.old_controller.content.slice(F.old_controller.content.indexOf("\ndef sha("))===F.controller.content.slice(F.controller.content.indexOf("\ndef sha(")));
  const ng=newRegions.find(x=>x.name==="NativeGate").text;
  C("all_seven_native_methods_unchanged",[...ng.matchAll(/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].length===7&&ng===oldRegions.find(x=>x.name==="NativeGate").text);
  C("both_signal_closures_unchanged",same([...ng.matchAll(/^ {8,}def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(x=>x[1]),["kill_group","interrupt"]));
  C("strict_flags_and_caps_unchanged",F.controller.content.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&F.controller.content.includes("CAP=8*1024**3\nBUDGET=1200"));
  C("all_original_input_pins_and_file_lists_unchanged",F.controller.content.slice(F.controller.content.indexOf("INPUT_PINS="),F.controller.content.indexOf("\ndef sha("))===F.old_controller.content.slice(F.old_controller.content.indexOf("INPUT_PINS="),F.old_controller.content.indexOf("\ndef sha(")));
  for(const[role,p]of Object.entries(contract.roles)){
    const f=role==="controller"?F.controller:F.roles[role];
    full("current_role_"+role,f,p);
    if(role!=="controller"){
      C("role_preserved_from_genuine_baselines_"+role,same(p,prior[role])&&same(p,rootPrior[role])&&same(p,bc.roles[role]));
      C("role_not_changed_in_actual_git_delta_"+role,!F.git_delta.files.some(x=>x.filename===p.path));
    }
  }
  const expectedScopePaths=[
    "status","source_commit","activation_base","root_control_review","independent_control_review",
    "targets.0.source_origin_commit","targets.0.source_origin_path","targets.0.source_bytes","targets.0.source_sha256","targets.0.source_git_blob",
    "targets.0.audit_origin_commit","targets.0.audit_origin_path",
    "targets.0.original_source_review.commit","targets.0.original_source_review.path","targets.0.original_source_review.bytes","targets.0.original_source_review.sha256","targets.0.original_source_review.git_blob"
  ].sort();
  const scopePaths=diff(before,scope),contractPaths=diff(bc,contract);
  C("exact_17_scope_bindings_and_freeze_resets",same(scopePaths.map(x=>x.path.join(".")).sort(),expectedScopePaths),scopePaths.map(x=>x.path.join(".")));
  C("same_single_module_and_two_endpoints",scope.targets.length===1&&same(scope.targets.map(x=>x.module),before.targets.map(x=>x.module))&&same(scope.targets[0].endpoints,before.targets[0].endpoints)&&scope.targets[0].endpoints.length===2);
  C("fixed_counts_1_2_3_1",scope.new_module_count===1&&scope.new_endpoint_count===2&&scope.new_native_stages===3&&scope.old_module_count===1&&contract.new_module_count===1&&contract.new_endpoint_count===2&&contract.new_native_stages===3&&contract.old_module_count===1);
  C("scope_is_unfrozen",scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
  C("zero_old_native_ledger_and_tool_actions",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false&&scope.pending119_dependencies.length===0);
  C("contract_matches_unchanged_parser",contract.required_schema==="p196-r126-oldest-prefix-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0);
  C("actual_reviewed_commit_binding",contract.reviewed_commit===F.config.reviewed&&contract.source_snapshot===F.config.reviewed);
  C("same_six_role_inventory",same(Object.keys(contract.roles).sort(),Object.keys(bc.roles).sort())&&Object.keys(contract.roles).length===6);
  C("contract_changes_only_reviewed_documentary_fields",contractPaths.every(x=>F.allowed_contract_paths.includes(x.path.join("."))),contractPaths.map(x=>x.path.join(".")));
  const t=scope.targets[0],old=before.targets[0];
  for(const field of ["module","endpoints","imports","source_path","audit_path","source_axiom_commands","audit_axiom_commands","source_axiom_namespace","source_axiom_resolved_endpoints","explicit_imported_types","source_or_audit_edited"])
    C("unchanged_target_interface_"+field,same(t[field],old[field]));
  full("current_source_copy",F.source,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
  full("current_source_origin",F.source_origin,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
  C("complete_source_origin_copy_equal",F.source.content===F.source_origin.content);
  full("current_audit_copy",F.audit,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob});
  full("current_audit_origin",F.audit_origin,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob});
  C("complete_audit_origin_copy_equal",F.audit.content===F.audit_origin.content);
  C("all_audit_bytes_preserved",t.audit_bytes===old.audit_bytes&&t.audit_sha256===old.audit_sha256&&t.audit_git_blob===old.audit_git_blob&&!F.git_delta.files.some(x=>x.filename===t.audit_path));
  full("genuine_current_source_peer",F.source_peer,t.original_source_review);
  full("local_current_source_peer",F.local_peer,t.original_source_review);
  C("complete_source_peer_origin_copy_equal",F.source_peer.content===F.local_peer.content);
  C("peer_schema_pass_and_native_boundary",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_passed===76&&peer.checks_failed===0&&peer.blockers.length===0&&peer.native_acceptance===false&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
  C("peer_exact_current_source_pair",peer.reviewed_commit==="43fa0e763df9c2c80e7a53af1fe27ae60370f10f"&&peer.reviewed_commit===t.source_origin_commit&&t.audit_origin_commit===peer.reviewed_commit);
  C("peer_same_module_and_endpoints",peer.module===t.module&&same(peer.endpoints,t.endpoints));
  for(const role of ["source","audit"]){
    C("exact_peer_"+role+"_origin_commit",peer[role].commit===t[role+"_origin_commit"]);
    C("exact_peer_"+role+"_origin_path",peer[role].path===t[role+"_origin_path"]);
    C("exact_peer_"+role+"_full_pin",peer[role].bytes===t[role+"_bytes"]&&peer[role].sha256===t[role+"_sha256"]&&peer[role].git_blob_sha1===t[role+"_git_blob"]);
  }
  const patch=peer.actual_delta.patch;
  C("one_source_replacement_full_forward_inverse",F.old_source.content.split(patch.before).length===2&&F.source.content.split(patch.after).length===2&&F.old_source.content.replace(patch.before,patch.after)===F.source.content&&F.source.content.replace(patch.after,patch.before)===F.old_source.content);
  C("source_net89_bytes_matches_genuine_peer",digestText(F.source.content).bytes-digestText(F.old_source.content).bytes===89);
  const publicTypes={},oldPublic={},expanded={};
  const types=(s,out)=>{for(const m of s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))out[t.module+"."+m[1]]=s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)).trim();};
  types(F.source.content,publicTypes);types(F.old_source.content,oldPublic);
  const examples=[...F.audit.content.matchAll(/^example\b/gm)];
  for(let i=0;i<examples.length;i++){const m=examples[i];expanded[t.endpoints[i]]=F.audit.content.slice(m.index+m[0].length,F.audit.content.indexOf(":=",m.index+m[0].length)).trim();}
  C("both_complete_public_types_unchanged",Object.keys(publicTypes).length===2&&same(publicTypes,oldPublic));
  C("both_full_imported_types_match_peer_and_source",examples.length===2&&same(publicTypes,expanded)&&same(peer.full_public_types,publicTypes)&&same(peer.full_expanded_types,expanded));
  const configLines=s=>s.split("\n").filter(x=>/^(import |open |namespace |end |set_option |#print axioms )/.test(x));
  C("source_import_options_and_axiom_commands_unchanged",same(configLines(F.source.content),configLines(F.old_source.content)));
  C("unchanged_preflight_requires_both_origin_pairs",F.controller.content.includes('assert entry["commit"]==target[role+"_origin_commit"]')&&F.controller.content.includes('assert entry["path"]==target[role+"_origin_path"]'));
  const project=JSON.parse(F.roles.project_closure.content);
  C("one_foundation_original_module_only",project.old_module_count===1&&project.old_modules.length===1&&
    (typeof project.old_modules[0]==="string"?project.old_modules[0]:project.old_modules[0].module)==="P196.Foundations.LychrelDigitSums");
  C("foundation_provider_and_restoration_code_unchanged",
    F.controller.content.includes("EXPECTED_OLD_MODULES=[FOUNDATION]")&&
    newRegions.find(x=>x.name==="restore_original_imports").text===oldRegions.find(x=>x.name==="restore_original_imports").text);
  C("no_workflow_or_accepted_source_change",F.git_delta.files.every(x=>x.filename.startsWith(F.config.prefix+"/"))&&!F.git_delta.files.some(x=>x.filename.startsWith(".github/workflows/")||x.filename.startsWith("lean/")));
  C("current_gate_source_and_peer_git_blob_bindings",
    F.git_delta.files.find(x=>x.filename===t.source_path)?.sha===F.source.sha&&
    F.git_delta.files.find(x=>x.filename===F.config.prefix+"/"+t.original_source_review.local_file)?.sha===F.local_peer.sha);
  C("unchanged_native_parser_replays_full_types",F.controller.content.includes('assert public==expanded')&&F.controller.content.includes('assert review["source_api_reviews_preserved"] is True and review["source_audit_changed"] is False'));
  C("original_failure_metadata_exact_run",failure.run_id===51888796390&&failure.job_id===160425113496);
  const failed=checks.filter(x=>!x.pass);
  return{
    schema:"p196-oldest-prefix-initial-width-independent-control-checks-v1",
    status:failed.length?"CONTROL_SOURCE_BLOCKED":"CONTROL_SOURCE_PASS_NATIVE_PENDING",
    reviewed_commit:F.config.reviewed,complete_preparation:F.config.final,
    passed:checks.length-failed.length,failed:failed.length,checks,
    scope_paths:scopePaths,contract_paths:contractPaths,
    runtime_regions:newRegions.map(x=>({name:x.name,...digestText(x.text)})),
    source_patch:patch,source_math_reproofs:0,native_commands:0,original_terminal_requests:0,
    original_payload_requests:0,accepted_proof_reexecutions:0,original196_status:"UNRESOLVED"
  };
}


function verifyOldestInitialWidthFinalBindings(F,digestText){
 const r=verifyOldestInitialWidthControls(F,digestText),checks=r.checks;
 const C=(name,pass,evidence)=>checks.push({name,pass:pass===true,...(evidence===undefined?{}:{evidence})});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const same=(a,b)=>stable(a)===stable(b),copy=x=>JSON.parse(JSON.stringify(x));
 const pins=(f,p)=>{const q=digestText(f.content);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob&&f.sha===q.git_blob;};
 const patchJson=(v,patches,inverse)=>{
   const x=copy(v);
   for(const p of inverse?[...patches].reverse():patches){
     const path=p.path.slice(1).split("/").map(s=>s.replace(/~1/g,"/").replace(/~0/g,"~"));
     let at=x;for(const key of path.slice(0,-1))at=at[key];
     const key=path[path.length-1],from=inverse?"after":"before",to=inverse?"before":"after";
     const exists=Object.prototype.hasOwnProperty.call(at,key);
     if(exists!==p[from+"_exists"]||(exists&&!same(at[key],p[from])))throw Error("Patch premise differs: "+p.path);
     if(p[to+"_exists"])at[key]=copy(p[to]);else if(Array.isArray(at))at.splice(Number(key),1);else delete at[key];
   }
   return x;
 };
 const delta=JSON.parse(F.control_delta.content),functions=JSON.parse(F.function_bindings.content),prior=JSON.parse(F.prior_peer.content);
 C("author_delta_exact_retired_baseline_and_source_pair",delta.baseline_commit===F.config.baseline&&delta.source_pair===F.config.source_pair);
 C("author_controller_delta_has_only_one_exact_literal",delta.controller.patches.length===1&&
   F.old_controller.content.slice(delta.controller.patches[0].offset_before,delta.controller.patches[0].offset_before+delta.controller.patches[0].before.length)===delta.controller.patches[0].before&&
   F.old_controller.content.replace(delta.controller.patches[0].before,delta.controller.patches[0].after)===F.controller.content&&
   pins(F.old_controller,delta.controller.before)&&pins(F.controller,delta.controller.after));
 C("four_author_metadata_documents_exact_inventory",same(delta.metadata.map(x=>x.path).sort(),Object.keys(F.core_metadata).sort()));
 const patchCounts={};
 for(const d of delta.metadata){
   const f=F.core_metadata[d.path],name=d.path.split("/").pop();
   C("author_metadata_raw_pins_"+name,pins(f.before,d.before)&&pins(f.after,d.after));
   C("author_metadata_structural_forward_inverse_"+name,
     same(patchJson(JSON.parse(f.before.content),d.patches,false),JSON.parse(f.after.content))&&
     same(patchJson(JSON.parse(f.after.content),d.patches,true),JSON.parse(f.before.content)));
   patchCounts[name]=d.patches.length;
 }
 C("author_metadata_patch_counts_are_17_5_21_9",same(patchCounts,{"scope.json":17,"CONTROL_REVIEW_CONTRACT.json":5,"INPUT_MANIFEST.json":21,"READINESS.json":9}));
 C("all_26_current_function_digest_pins",r.runtime_regions.length===26&&r.runtime_regions.every(x=>{const v=functions.top_level[x.name];return v?.unchanged===true&&x.bytes===v.bytes&&x.sha256===v.sha256&&x.git_blob===v.git_blob;}));
 const all=[...F.controller.content.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];
 const ix=all.findIndex(x=>x[1]==="NativeGate"),ng=F.controller.content.slice(all[ix].index,all[ix+1].index);
 const methods=[...ng.matchAll(/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map((m,i,a)=>({name:m[1],...digestText(ng.slice(m.index,a[i+1]?.index??ng.length))}));
 C("seven_method_pins_match_actual_and_genuine_prior",methods.length===7&&methods.every(x=>{const v=functions.native_methods[x.name],p=prior.executable_delta.method_bindings[x.name];return v?.unchanged===true&&x.bytes===v.bytes&&x.sha256===v.sha256&&x.git_blob===v.git_blob&&p.bytes===v.bytes&&p.sha256===v.sha256&&p.git_blob===v.git_blob;}));
 const closures=[...ng.matchAll(/^        def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(m=>{
   const tail=ng.slice(m.index),lines=tail.split("\n");let n=1;while(n<lines.length&&(!lines[n].trim()||/^ {9}/.test(lines[n])))n++;
   return{name:m[1],...digestText(lines.slice(0,n).join("\n")+"\n")};
 });
 C("two_closure_pins_match_actual",closures.length===2&&closures.every(x=>{const v=functions.native_closures[x.name];return v?.unchanged===true&&x.bytes===v.bytes&&x.sha256===v.sha256&&x.git_blob===v.git_blob;}));
 C("core_is_single_child_of_retired_baseline",F.core_git.parents.length===1&&F.core_git.parents[0].sha===F.config.baseline&&F.core_git.sha===F.config.reviewed);
 C("binding_is_single_child_of_reviewed_core",F.binding_git.parents.length===1&&F.binding_git.parents[0].sha===F.config.reviewed&&F.binding_git.sha===F.config.binding);
 C("final_receipt_is_single_child_of_binding",F.final_git.parents.length===1&&F.final_git.parents[0].sha===F.config.binding&&F.final_git.sha===F.config.final);
 const fb=JSON.parse(F.final_binding_delta.content),scope=JSON.parse(F.final_scope.content),contract=JSON.parse(F.contract.content);
 C("final_delta_exact_core_and_tree",fb.source_snapshot===F.config.reviewed&&fb.source_tree===F.core_git.tree.sha&&fb.baseline_commit===F.config.baseline);
 const finalDocNames=["scope.json","CONTROL_REVIEW_CONTRACT.json","INPUT_MANIFEST.json","READINESS.json","CHECKPOINT.md","PREPARATION_MANIFEST.json"];
 C("six_final_documentary_changes_exact",same(fb.patches.map(x=>x.path).sort(),finalDocNames.map(x=>F.config.prefix+"/"+x).sort()));
 for(const d of fb.patches){
   const f=F.binding_documents[d.path],name=d.path.split("/").pop();
   C("final_documentary_full_raw_before_after_"+name,pins(f.before,d.before)&&pins(f.after,d.after)&&f.before.content===d.before_text&&f.after.content===d.after_text);
   if(d.json_leaf_patches)C("final_documentary_structural_forward_inverse_"+name,
      same(patchJson(JSON.parse(d.before_text),d.json_leaf_patches,false),JSON.parse(d.after_text))&&
      same(patchJson(JSON.parse(d.after_text),d.json_leaf_patches,true),JSON.parse(d.before_text)));
 }
 const expectedFinalScope=JSON.parse(F.scope.content);expectedFinalScope.source_commit=F.config.reviewed;
 C("final_scope_only_binds_existing_source_field",same(scope,expectedFinalScope));
 C("final_scope_unfrozen_and_root_peer_base_null",scope.status==="UNFROZEN"&&["root_control_review","independent_control_review","activation_base"].every(k=>scope[k]===null));
 C("final_scope_contract_and_core_agree",scope.source_commit===contract.reviewed_commit&&contract.reviewed_commit===F.config.reviewed&&contract.source_snapshot===F.config.reviewed);
 const shape=x=>x.files.map(f=>({path:f.filename,status:f.status})).sort((a,b)=>a.path.localeCompare(b.path));
 const expectedCoreBinding=[...finalDocNames.map(x=>({path:F.config.prefix+"/"+x,status:"modified"})),{path:F.config.prefix+"/initial-width-retry/FINAL_BINDING_DELTA.json",status:"added"}].sort((a,b)=>a.path.localeCompare(b.path));
 C("actual_core_to_binding_is_only_six_docs_plus_delta",same(shape(F.core_to_binding),expectedCoreBinding));
 C("actual_binding_to_final_is_only_readback_receipt",same(shape(F.binding_to_final),[{path:F.config.prefix+"/initial-width-retry/READBACK_RECEIPT.json",status:"added"}]));
 C("actual_baseline_to_final_is_exactly_nine_modified_eight_added",F.baseline_to_final.files.length===17&&F.baseline_to_final.files.filter(x=>x.status==="modified").length===9&&F.baseline_to_final.files.filter(x=>x.status==="added").length===8&&F.baseline_to_final.files.every(x=>x.filename.startsWith(F.config.prefix+"/")));
 C("no_final_workflow_controller_source_audit_peer_change",F.core_to_binding.files.concat(F.binding_to_final.files).every(x=>!["prepare_oldest_prefix_gate.py","research-serotine95-oldest-prefix.yml.txt","sources/OldestSeedFoldedPrefixImageObstruction.lean.txt","sources/ImportedAudit.lean.txt","reviews/OldestPrefix.COMBINED_REVIEW.json"].some(y=>x.filename===F.config.prefix+"/"+y)));
 const receipt=JSON.parse(F.author_receipt.content);
 C("author_receipt_fixed_final_bindings",receipt.core_commit===F.config.reviewed&&receipt.binding_commit===F.config.binding&&receipt.reviewed_commit===F.config.reviewed&&receipt.source_pair===F.config.source_pair&&receipt.descriptor===contract.target_descriptor_sha256&&receipt.complete_readbacks===24&&receipt.readbacks.length===24);
 C("all_24_author_readback_records_independently_authenticated",receipt.readbacks.every(x=>{const f=F.readback_bodies[x.commit+":"+x.path];return f&&pins(f,x)&&x.reported_git_blob===f.sha&&x.full_content_equal===true&&x.status==="PASS";}));
 C("actual_final_receipt_full_pin",pins(F.author_receipt,{bytes:17064,sha256:"05b6d27cafacd83fb0563d56e6479fb7359bddb720b7f6f853b6feb4af7af7f8",git_blob:"545519710f4f1d395e4ceb89dc8c92f53fc3d689"}));
 C("receipt_native_boundary_is_honest",receipt.native_acceptance===false&&receipt.original_binary_reads===0&&Object.values(receipt.operations).every(x=>x===0||x===false));
 C("all_four_original_git_placements_unchanged_in_actual_diff",receipt.original_placement_metadata.length===4&&receipt.original_placement_metadata.every(x=>x.pass===true&&x.actual===x.git_blob&&!F.baseline_to_final.files.some(y=>y.filename===x.path)));
 const manifest=JSON.parse(F.binding_documents[F.config.prefix+"/PREPARATION_MANIFEST.json"].after.content);
 C("final_preparation_manifest_exact_source_snapshot",manifest.reviewed_commit===F.config.reviewed&&manifest.source_snapshot===F.config.reviewed&&manifest.source_tree===F.core_git.tree.sha&&manifest.scope_source_commit===F.config.reviewed);
 const failed=checks.filter(x=>!x.pass);
 return{...r,status:failed.length?"CONTROL_SOURCE_BLOCKED":"CONTROL_SOURCE_PASS_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,
   binding_commit:F.config.binding,final_commit:F.config.final,method_bindings:methods,closure_bindings:closures,metadata_patch_counts:patchCounts,
   actual_final_diff:shape(F.baseline_to_final),independently_authenticated_author_readback_records:24,final_receipt_authenticated:true,
   qualification:"Current core scope remains the executable source snapshot. The final child binds its existing source_commit field to that core; root review, peer review and activation_base remain null. JSON inverses are structural; all claimed raw pins and raw final before/after bodies are independently authenticated."};
}
