function validateNative650(input,H){
 const out=[];const check=(name,pass,detail)=>out.push({name,pass:Boolean(pass),detail});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {files:F,plan:P,oldPlan:O,oldConstruction:C,providerFiles:PF,manifest:M,targets:T,peer:R}=input;
 check("fixed_scope",P.targets.length===41&&P.targets.reduce((n,r)=>n+r.theorem_body_count,0)===451&&P.targets.reduce((n,r)=>n+r.expected_audits.length,0)===268&&P.targets.reduce((n,r)=>n+r.source_bytes,0)===1056348);
 check("targets_literal_to_root_selected_records",eq(P.targets,T));check("accepted684_and351",P.accepted_catalog_unchanged===684&&P.authority.accepted_pairs===351&&P.authority.maximum_ordinal===684);
 check("frozen_parent",P.base_authority.commit==="236a85270454c8641df380040fe6d8ddaf8f0a79"&&P.base_authority.tree==="02720ca63a4f9a85cd4818eb141bdb8ab2d9820e");
 check("resources_literal",eq(P.resources,O.resources));check("builder_literal",P.builder.sha256===O.builder.sha256&&P.builder.git_blob===O.builder.git_blob&&P.builder.invocation_count===41);
 const oldTargets=O.targets.slice(4);check("removed_only_accepted681_through684",oldTargets.length===41);
 for(let i=0;i<T.length;i++){const t=T[i],o=oldTargets[i];check("position:"+i,t.position===i+1);check("module:"+i,t.module===o.module);check("imports:"+i,eq(t.direct_imports,o.direct_imports));check("audits:"+i,eq(t.expected_audits,o.expected_audits));check("body_count:"+i,t.theorem_body_count===o.theorem_body_count);if(i>0)check("literal_source:"+i,t.source_git_blob===o.source_git_blob&&t.source_sha256===o.source_sha256&&t.source_bytes===o.source_bytes);}
 check("NineOpeningRows_repair",T[0].source_git_blob==="8d9b5fe56ccea6b42103145c5b39a418af939674"&&T[0].source_bytes===10720&&T[0].source_sha256==="7c574ddce9421279d0d0b4c70e7065024bdc941178b1ba68662be34827b684cc");
 const core=JSON.parse(F["core684.json"]);const closure=JSON.parse(F["accepted351_closure.json"]);const cat=JSON.parse(F["provider_catalog.json"]);
 check("core_hash",H.id(F["core684.json"]).sha256===P.authority.core_sha256);check("closure_hash",H.id(F["accepted351_closure.json"]).sha256===P.authority.closure_sha256);check("catalog_hash",H.id(F["provider_catalog.json"]).sha256===P.provider_catalog.sha256);
 check("scope_hash",H.id(F["root_authority/ROOT_SCOPE.json"]).sha256===P.scope_revision.root_scope_sha256);
 check("qualified_audit_hash",H.id(F[P.audit_name_authority.file]).sha256===P.audit_name_authority.sha256);
 check("provider_peer",R.status==="PASS_COMPLETE_CORRECTED_PROVIDER_SOURCE_METADATA_INTERFACE"&&R.validation.checks===17820&&R.validation.failed===0&&R.actions.provider_runs===0);
 const provider=P.providers[0];check("sole_provider",P.providers.length===1&&provider.id==="original649"&&provider.pairs===351&&provider.bytes===284616411);
 const manifest=JSON.parse(F[provider.input_manifest_file]);check("provider_input_hash",H.id(F[provider.input_manifest_file]).sha256===provider.input_manifest_sha256);check("provider_inputs65",manifest.files.length===65);
 for(const row of manifest.files){const text=PF[row.path];check("provider_input_exists:"+row.path,typeof text==="string");if(typeof text==="string"){const id=H.id(text);check("provider_input_identity:"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&id.git_blob===row.git_blob);}}
 const oldRows=new Map(C.control_files.map(r=>[r.path,r]));const runtimeNames=new Set();for(const row of M.files){check("unique_runtime:"+row.path,!runtimeNames.has(row.path));runtimeNames.add(row.path);if(Object.hasOwn(F,row.path)){const id=H.id(F[row.path]);check("current_runtime:"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&id.git_blob===row.git_blob);}else{const prior=oldRows.get(row.path);check("literal_runtime:"+row.path,prior&&prior.bytes===row.bytes&&prior.sha256===row.sha256&&prior.git_blob===row.git_blob);}}
 check("no_manifest_cycle",!runtimeNames.has("controls_manifest.json")&&!runtimeNames.has("workflow.template.yml.txt")&&!runtimeNames.has("BINDING.json")&&!runtimeNames.has("MANIFEST.json"));
 const planId=H.id(F["target_plan.json"]);for(const name of ["run_new_targets.py","restore_runtime36.py"])check("plan_pin:"+name,F[name].includes('PLAN_SHA = "'+planId.sha256+'"'));
 check("workflow_manifest_pin",F["workflow.template.yml.txt"].includes("--manifest-sha "+H.id(F["controls_manifest.json"]).sha256));
 for(const name of ["run_new_targets.py","restore_runtime36.py","validate_static.py","workflow.template.yml.txt"])check("no_draft_markers:"+name,!/ROOT650_|original648|selected347|copy347|core680|1212935364|2119424626/.test(F[name]));
 check("exact_upload_exclusion",eq(P.upload_only_exclusions,["p196_native650_original649_copy351/P196_Original649_52146874917.zip"])&&F["workflow.template.yml.txt"].includes("!"+String.fromCharCode(36)+"{{ runner.temp }}/"+P.upload_only_exclusions[0]));
 check("archive_bound",F["run_new_targets.py"].includes("1238610005")&&F["run_new_targets.py"].includes("2150751858"));
 check("41_status",F["run_new_targets.py"].includes("PASS_41_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING")&&!F["run_new_targets.py"].includes("PASS_45_"));
 check("single_attempt_branch",F["workflow.template.yml.txt"].includes("github.run_attempt == 1")&&F["workflow.template.yml.txt"].includes("refs/heads/"+P.activation_branch));
 check("same_resource_guards",P.resources.rlimit_as_bytes===8589934592&&P.resources.rlimit_cpu_seconds===1200&&P.resources.subprocess_wall_timeout_seconds===1200&&P.resources.lean_threads===1&&P.resources.max_heartbeats===4000000);
 check("no_automatic_acceptance",!P.acceptance.automatic_catalog_append&&P.acceptance.root_original_intake_required&&!P.acceptance.recompile_accepted&&!P.acceptance.replay_accepted);
check("current_exact_staged_702",F["run_new_targets.py"].includes("actual_staged == expected_staged and len(actual_staged) == 702")&&!F["run_new_targets.py"].includes("len(actual_staged) == 694"));
 check("current_copy351_script",H.id(PF["copy_original649_selected351.py"]).git_blob==="1bc9c86b66bfdf36e9a56ac84f2a2f6ac92a3ee2"&&provider.source_identity.git_blob==="1bc9c86b66bfdf36e9a56ac84f2a2f6ac92a3ee2");
 check("current_copy351_consumer",H.id(PF["consumer_contract.json"]).git_blob==="fc2d25fa7da9e6671feff0e16cf1e20044c82115"&&provider.consumer_contract.git_blob==="fc2d25fa7da9e6671feff0e16cf1e20044c82115");
 check("actual_retained_runtime_root",provider.runtime_archive.archive_suffix==="p196_native649_original648_copy347/runtime/P196_Completion36_Runtime_51818078399.zip");
 check("source_peer_full",P.targets[0].source_git_blob==="8d9b5fe56ccea6b42103145c5b39a418af939674"&&P.providers[0].peer.checks===17820);
 return {schema:"p196-native650-root-static-bindings/v1",checks:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,results:out,compiler_executed:false,provider_executed:false,final_independent_control_peer_required:true};
}