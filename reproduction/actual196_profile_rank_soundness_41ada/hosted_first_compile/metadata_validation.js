function validateRankHostedSource(files, parentFiles, phaseFiles, sha256, utf8bytes) {
  const checks=[];function ok(name,value){checks.push({name,pass:value===true});if(!value)throw Error(name);}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),read=p=>JSON.parse(files[p]);
  const plan=read("plan.json"),req=read("requirements.json"),oldReq=JSON.parse(parentFiles["requirements.json"]),phasePlan=JSON.parse(phaseFiles["first_compile_plan.json"]);
  const sourceInv=read("history/parent_source_inventory.json"),ep=JSON.parse(phaseFiles["harness/endpoint_plan.json"]),inputs=JSON.parse(phaseFiles["harness/execution_inputs.json"]);
  for(const [p,raw]of Object.entries(parentFiles))ok("historical_parent:"+p,files["history/route_hosted_parent/"+p]===raw);
  ok("all_47_prepared_sources",sourceInv.files.length===47&&new Set(sourceInv.files.map(r=>r.path)).size===47);
  for(const r of sourceInv.files){ok("prepared_sha:"+r.path,sha256(phaseFiles[r.path])===r.sha256);ok("prepared_size:"+r.path,utf8bytes(phaseFiles[r.path]).length===r.bytes);ok("prepared_blob:"+r.path,/^[0-9a-f]{40}$/.test(r.git_blob));}
  ok("source_commit_binding",sourceInv.commit===plan.compile_preparation_commit&&sourceInv.prefix===plan.parent_source_prefix);
  for(const [key,path]of Object.entries({workflow_sha256:"workflow.yml.draft",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",scope_authorization_sha256:"history/hosted_scope_authorization.json",parent_source_inventory_sha256:"history/parent_source_inventory.json",prior_source_observation_sha256:"history/prior_source_observation.json",actual_count_derivation_sha256:"history/actual_count_derivation.json",installer_derivation_sha256:"derivations/installer.json"}))ok("hosted_plan_pin:"+key,plan[key]===sha256(files[path]));
  for(const [key,path]of Object.entries({harness_sha256:"harness/compile_new_module.py",execution_inputs_sha256:"harness/execution_inputs.json",inventory_sha256:"harness/import_inventory.json",endpoint_plan_sha256:"harness/endpoint_plan.json",original_compile_plan_sha256:"first_compile_plan.json",source_api_review_sha256:"independent_source_review.json"}))ok("prepared_plan_pin:"+key,plan[key]===sha256(phaseFiles[path]));
  ok("original_destinations_exact",same(req.destinations,oldReq.destinations)&&req.destinations.length===819);
  ok("original_contents_exact",same(req.contents,oldReq.contents)&&Object.keys(req.contents).length===542);
  ok("original_artifacts_runtime_exact",same(req.artifacts,oldReq.artifacts)&&same(req.runtime,oldReq.runtime)&&req.artifacts.length===3);
  const oldMap=Object.fromEntries(inputs.protected_files.map(r=>[r.path,r.sha256])),destMap=Object.fromEntries(req.destinations.map(r=>[r.path,r.sha256]));
  ok("restore_matches_exact_inputs",Object.keys(destMap).length===819&&Object.entries(oldMap).every(([p,h])=>destMap[p]===h));
  for(const r of req.destinations){const c=req.contents[r.content_key];ok("destination_payload:"+r.path,!!c&&r.content_key===r.sha256&&c.sha256===r.sha256&&c.bytes===r.bytes);}
  const allowedKinds=new Set(["git_blob","runtime_manifest_field","artifact_member","gzip_decode","zip_member","base64_zip_member"]);
  for(const [key,r]of Object.entries(req.contents)){ok("payload_identity:"+key,/^[0-9a-f]{64}$/.test(key)&&key===r.sha256&&Number.isInteger(r.bytes)&&r.bytes>=0&&allowedKinds.has(r.kind));}
  ok("exact_scope",plan.module===phasePlan.module&&plan.module_count===1&&plan.endpoint_count===3&&plan.accepted_dependencies===79&&plan.target_closure===80&&plan.protected_paths===819&&plan.distinct_payloads===542&&plan.prospective_compile_protection_entries===820);
  ok("qualified_endpoints",same(plan.endpoints,ep.endpoints.map(x=>ep.namespace+"."+x)));
  ok("standard_runtime_pins",plan.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&plan.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
  for(const p of ["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"])ok("unchanged_helper:"+p,files[p]===parentFiles[p]);
  for(const [name,path]of Object.entries({restorer:"restore_inputs.py",installer:"install_new_source.py",workflow:"workflow.yml.draft",controller:"run_first_compile.py"})){
    const d=read("derivations/"+name+".json");let raw=files[path];ok("derived_current:"+name,sha256(raw)===d.sha256);
    for(const e of [...d.edits].reverse()){ok("inverse_after:"+name+":"+e.after_sha256,sha256(raw)===e.after_sha256);for(const at of [...e.result_positions].reverse()){ok("inverse_span:"+name+":"+at,raw.slice(at,at+e.new.length)===e.new);raw=raw.slice(0,at)+e.old+raw.slice(at+e.new.length);}ok("inverse_before:"+name+":"+e.before_sha256,sha256(raw)===e.before_sha256);}
    ok("full_inverse:"+name,raw===parentFiles[path]);
  }
  const controller=files["run_first_compile.py"],installer=files["install_new_source.py"],restorer=files["restore_inputs.py"],workflow=files["workflow.yml.draft"];
  ok("coordinator_plan_literal",controller.includes("PLAN_SHA = '"+sha256(files["plan.json"])+"'"));
  ok("restorer_requirements_literal",restorer.includes("REQUIREMENTS_SHA = '"+sha256(files["requirements.json"])+"'"));
  ok("installer_typed_null_guard",installer.includes("REVIEW_SHA = None")&&installer.indexOf("raise RuntimeError('Independent rank-soundness compile operations review is unbound')")<installer.indexOf("review_path=Path("));
  const execute=controller.slice(controller.indexOf("def execute("),controller.indexOf("\ndef main("));
  ok("coordinator_typed_null_before_API",execute.indexOf("operations_pin = plan['compile_operations_review_sha256']")<execute.indexOf("context(package, plan, evidence)")&&execute.includes("type(operations_pin) is str and re.fullmatch('[0-9a-f]{64}', operations_pin) is not None"));
  ok("no_executable_dispatch","dispatch.json" in files===false);
  ok("no_active_workflow",Object.keys(files).every(p=>!p.startsWith(".github/workflows/")));
  ok("owned_branch_draft",plan.branch==="research/41ada-profile-rank-soundness-first-compile"&&workflow.includes("branches: ["+plan.branch+"]"));
  ok("exact_depth_source_size",controller.split("plan['source_sha256'], 4286").length-1===2);
  ok("old_exit137_only_history",!controller.includes("EXIT_137")&&!controller.includes("original_metadata_preparation"));
  ok("depth_boundary_preserved",controller.includes("'original_source_boundary': 'SOURCE_ONLY_UNCOMPILED_RANK_SOUNDNESS_HISTORY_PRESERVED'"));
  for(const k of ["compile_operations_review_sha256","first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","independent_hosted_review_sha256"])ok("typed_null:"+k,plan[k]===null);
  ok("strict_resources",same(plan.compiler_command,phasePlan.proposed_argv)&&plan.first_timeout_seconds===60&&plan.per_attempt_maximum_seconds===1200&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&plan.hosted_target_compile_limit===1);
  ok("always_retained",workflow.includes("if: always()")&&workflow.includes("retention-days: 30")&&workflow.includes("/tmp/p196_profile_rank_soundness_compile_staging"));
  ok("read_only_permissions",workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write")&&!workflow.includes("actions: write"));
  ok("runtime_419_unchanged",[controller,restorer,installer].every(raw=>raw.includes("lean-4.19.0-linux")&&!raw.includes("lean-1.19.0")));
  for(const [p,raw]of Object.entries(files))ok("safe_text_path:"+p,typeof raw==="string"&&!p.startsWith("/")&&!p.split("/").some(x=>x==="."||x===".."));
  return {schema:"p196-rank-soundness-hosted-source-metadata-validation-v1",status:"PASS_INERT_SOURCE_METADATA_ONLY",checks:checks.length,failures:[],module:plan.module,modules:1,endpoints:3,source_sha256:plan.source_sha256,plan_sha256:sha256(files["plan.json"]),coordinator_sha256:sha256(controller),accepted_dependencies:79,closure:80,original_protected_paths:819,prospective_compile_protections:820,original_payloads:542,parent_source_files:47,historical_route_files:42,compile_operations_review_bound:false,actual_compile:null,restoration_calls:0,AST_calls:0,compiler_calls:0,checker_calls:0,controls:0,native_queries:0,refs_created:0,checks_performed:checks};
}
