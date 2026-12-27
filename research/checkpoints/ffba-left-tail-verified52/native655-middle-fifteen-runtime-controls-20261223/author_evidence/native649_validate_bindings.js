function validateNative649(input,H){
 const out=[];const check=(name,pass,detail)=>out.push({name,pass:Boolean(pass),detail});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {files:F,plan:P,oldPlan:O,oldConstruction:C,providerFiles:PF,manifest:M,targets:T,peer:R}=input;
 check("fixed_scope",P.targets.length===45&&P.targets.reduce((n,r)=>n+r.theorem_body_count,0)===493&&P.targets.reduce((n,r)=>n+r.expected_audits.length,0)===294&&P.targets.reduce((n,r)=>n+r.source_bytes,0)===1136271);
 check("targets_literal_to_root_selected_records",eq(P.targets,T));check("accepted680_and347",P.accepted_catalog_unchanged===680&&P.authority.accepted_pairs===347&&P.authority.maximum_ordinal===680);
 check("frozen_parent",P.base_authority.commit==="1b8727d0fb035df803b0e82ff47a999d9481b21f"&&P.base_authority.tree==="73add2403963252e472a911a6acfe4a1f0ab7e5a");
 check("resources_literal",eq(P.resources,O.resources));check("builder_literal",P.builder.sha256===O.builder.sha256&&P.builder.git_blob===O.builder.git_blob&&P.builder.invocation_count===45);
 const oldTargets=O.targets.slice(1);check("removed_only_accepted680",oldTargets.length===45);
 for(let i=0;i<T.length;i++){const t=T[i],o=oldTargets[i];check("position:"+i,t.position===i+1);check("module:"+i,t.module===o.module);check("imports:"+i,eq(t.direct_imports,o.direct_imports));check("audits:"+i,eq(t.expected_audits,o.expected_audits));check("body_count:"+i,t.theorem_body_count===o.theorem_body_count);if(i>0)check("literal_source:"+i,t.source_git_blob===o.source_git_blob&&t.source_sha256===o.source_sha256&&t.source_bytes===o.source_bytes);}
 check("Ten_repair",T[0].source_git_blob==="83044c9ffe28533ed193905f55aff1a050d79306"&&T[0].source_bytes===20601&&T[0].source_sha256==="a26f3066e13f15946ce317c531b05f67de258ed8f84bc121323bdf44a50636b8");
 const core=JSON.parse(F["core680.json"]);const closure=JSON.parse(F["accepted347_closure.json"]);const cat=JSON.parse(F["provider_catalog.json"]);
 check("core_hash",H.id(F["core680.json"]).sha256===P.authority.core_sha256);check("closure_hash",H.id(F["accepted347_closure.json"]).sha256===P.authority.closure_sha256);check("catalog_hash",H.id(F["provider_catalog.json"]).sha256===P.provider_catalog.sha256);
 check("scope_hash",H.id(F["root_authority/ROOT_SCOPE.json"]).sha256===P.scope_revision.root_scope_sha256);
 check("qualified_audit_hash",H.id(F[P.audit_name_authority.file]).sha256===P.audit_name_authority.sha256);
 check("provider_peer",R.outcome.all_current_checks_pass&&R.validation.checks===22573&&R.validation.failed===0&&R.actions.provider===0);
 const provider=P.providers[0];check("sole_provider",P.providers.length===1&&provider.id==="original648"&&provider.pairs===347&&provider.bytes===278963820);
 const manifest=JSON.parse(F[provider.input_manifest_file]);check("provider_input_hash",H.id(F[provider.input_manifest_file]).sha256===provider.input_manifest_sha256);check("provider_inputs62",manifest.files.length===62);
 for(const row of manifest.files){const text=PF[row.path];check("provider_input_exists:"+row.path,typeof text==="string");if(typeof text==="string"){const id=H.id(text);check("provider_input_identity:"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&id.git_blob===row.git_blob);}}
 const oldRows=new Map(C.control_files.map(r=>[r.relative_path,r]));const runtimeNames=new Set();for(const row of M.files){check("unique_runtime:"+row.path,!runtimeNames.has(row.path));runtimeNames.add(row.path);if(Object.hasOwn(F,row.path)){const id=H.id(F[row.path]);check("current_runtime:"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&id.git_blob===row.git_blob);}else{const prior=oldRows.get(row.path);check("literal_runtime:"+row.path,prior&&prior.bytes===row.bytes&&prior.sha256===row.sha256&&prior.git_blob===row.git_blob);}}
 check("no_manifest_cycle",!runtimeNames.has("controls_manifest.json")&&!runtimeNames.has("workflow.template.yml.txt")&&!runtimeNames.has("BINDING.json")&&!runtimeNames.has("MANIFEST.json"));
 const planId=H.id(F["target_plan.json"]);for(const name of ["run_new_targets.py","restore_runtime36.py"])check("plan_pin:"+name,F[name].includes('PLAN_SHA = "'+planId.sha256+'"'));
 check("workflow_manifest_pin",F["workflow.template.yml.txt"].includes("--manifest-sha "+H.id(F["controls_manifest.json"]).sha256));
 for(const name of ["run_new_targets.py","restore_runtime36.py","validate_static.py","workflow.template.yml.txt"])check("no_draft_markers:"+name,!/ROOT649_|original647|selected346|copy346|core679|1193891973|2098515339/.test(F[name]));
 check("exact_upload_exclusion",eq(P.upload_only_exclusions,["p196_native649_original648_copy347/P196_Original648_52137135251.zip"])&&F["workflow.template.yml.txt"].includes("!"+String.fromCharCode(36)+"{{ runner.temp }}/"+P.upload_only_exclusions[0]));
 check("archive_bound",F["run_new_targets.py"].includes("1212935364")&&F["run_new_targets.py"].includes("2119424626"));
 check("45_status",F["run_new_targets.py"].includes("PASS_45_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING")&&!F["run_new_targets.py"].includes("PASS_46_"));
 check("single_attempt_branch",F["workflow.template.yml.txt"].includes("github.run_attempt == 1")&&F["workflow.template.yml.txt"].includes("refs/heads/"+P.activation_branch));
 check("same_resource_guards",P.resources.rlimit_as_bytes===8589934592&&P.resources.rlimit_cpu_seconds===1200&&P.resources.subprocess_wall_timeout_seconds===1200&&P.resources.lean_threads===1&&P.resources.max_heartbeats===4000000);
 check("no_automatic_acceptance",!P.acceptance.automatic_catalog_append&&P.acceptance.root_original_intake_required&&!P.acceptance.recompile_accepted&&!P.acceptance.replay_accepted);
 return {schema:"p196-native649-root-static-bindings/v1",checks:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,results:out,compiler_executed:false,provider_executed:false,final_independent_control_peer_required:true};
}