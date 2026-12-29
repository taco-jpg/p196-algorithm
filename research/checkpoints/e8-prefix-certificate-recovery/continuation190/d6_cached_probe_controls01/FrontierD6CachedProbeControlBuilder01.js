function buildD6CachedProbeControls(input,U) {
 const checks=[];
 const same=(a,b)=>JSON.stringify(U.canon(a))===JSON.stringify(U.canon(b));
 const check=(name,ok,details=null)=>{checks.push({name,pass:!!ok,details});if(!ok)throw Error(name);};
 const before=input.old_plan,old=JSON.parse(before);
 check("actual_failed_plan_identity",U.textPin(before).git_blob==="ec7a9ff0ef60548c04b92eb18e7912bf894b847d");
 check("old_compact_serialization_exact",JSON.stringify(old)+"\n"===before);
 check("old_one_original_target",Object.keys(old.groups).length===1&&old.groups.d6first1088.length===1);
 check("original_source_exact",same(U.textPin(input.source),old.groups.d6first1088[0].source_pin));
 check("original_public_endpoint",same(old.groups.d6first1088[0].endpoints,["NeutralNineCap.DepthChainProduction.Depth6.BulkV1.Source001088Count001024.valid"]));
 check("original_universal_contract_retained",input.source.includes("theorem valid (hI : D2Inverse) : ValidRange (sourceCheck6 hI) 1088 1024 :="));
 check("original_scope_no_results",JSON.parse(input.original_summary).results.length===0);
 check("new_controller_identity",same(U.textPin(input.controller),input.integration.controller));
 check("new_restore_identity",same(U.textPin(input.restore),input.integration.restore_plan));
 check("new_cache_index_identity",same(U.textPin(input.cache_index),input.integration.restore_cache));
 const restore=JSON.parse(input.restore),index=JSON.parse(input.cache_index);
 check("restore514_count",restore.module_count===514&&restore.file_count===1028&&restore.total_bytes===512082051);
 check("restore1028_rows",restore.files.length===1028);
 check("cache_restoration_binding",same(index.restore_plan,input.integration.restore_plan));
 check("cache1044_560_484",index.physical_blob_count===1044&&index.cached_blob_count===560&&index.uncached_blob_count===484);
 check("cache33_bundles",index.bundles.length===33&&index.bundle_count===33);
 check("original_raw_four",restore.files.filter(x=>"raw_parts" in x).length===4);
 check("original_packed_ninetysix",restore.files.filter(x=>"packed_transport" in x).length===96);
 const modules=new Set(restore.files.map(x=>x.module));
 const imports=input.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 check("two_exact_direct_imports",same(imports,["P196.NeutralNineCap.EightBulkDepthChainProduction.Depth6","P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"]));
 for(const name of imports)check("admitted_direct_import:"+name,modules.has(name));
 check("unchanged_target_not_an_accepted_provider",!modules.has(old.groups.d6first1088[0].module));
 for(const p of index.bundles)check("published_bundle:"+p.packed_transport.git_blob,input.published_bundles.some(x=>x.full_readback_verified===true&&same(x.pin,p.packed_transport)));
 check("original_gate_source_identity",same(U.textPin(input.gate),{git_blob:old.gate.git_blob_sha,bytes:old.gate.bytes,sha256:old.gate.sha256}));
 check("actual_gate02",old.gate.git_blob_sha==="3bdff07b64b33662da2bb5067215b6c1129c69ce");
 const plan=JSON.parse(JSON.stringify(old));
 const pinAlias=p=>({git_blob_sha:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 plan.restore_plan=pinAlias(input.integration.restore_plan);
 plan.restored_modules=514;plan.restored_files=1028;plan.restored_bytes=512082051;
 plan.controller=pinAlias(input.integration.controller);
 plan.restore_cache=input.integration.restore_cache;
 plan.activation_preflight={
  status:"CACHE_AND_SOURCE_REVIEWS_CLOSED_CONTROL_PEER_AND_ROOT_ACTIVATION_PENDING",
  baseline_controls:{plan:U.textPin(before),workflow:U.textPin(input.old_workflow),bootstrap:U.textPin(input.old_bootstrap)},
  baseline_activation:"cecbb1d6869e05cf788a8d86f9862d58f77a61ed",
  actual_failed_probe:{run_id:52563356285,job_id:162636103608,native:"SKIPPED",observed_restored_files:836,original_restore_files:1186,custody:input.failure_custody,diagnosis:"Explicit original primary-quota waits; no quota allowance or shared-bucket inference."},
  original_source_unchanged:true,source_peer:input.source_peer,source_inventory:old.activation_preflight.source_inventory,
  source_author_index:old.activation_preflight.source_author_index,source_tree:old.activation_preflight.source_tree,
  source_checkpoint_is_historical_provenance:true,
  actual_source_binding:"The pinned controller fetches exact source_pin. Bootstrap verifies the three pinned controls and records actual GITHUB_SHA. Root must preserve the required source entry and exact controls in its activation commit.",
  required_activation_source_entry:old.activation_preflight.required_activation_source_entry,
  root_Production6_admission:old.activation_preflight.root_Production6_admission,
  root_Production6_provider_map:old.activation_preflight.root_Production6_provider_map,
  original593_restore:old.activation_preflight.accepted593_restore,
  current514_restore:input.integration.restore_plan,exact_target_import_projection:input.projection,
  import_projection_peer:input.projection_peer,
  cache_controller_author:input.controller_author,cache_controller_source_peer:input.controller_peer,
  cache_production_author:input.production_author,cache_production_peer:input.production_peer,
  cache_ready_handoff:input.ready_handoff,cache_preservation_commit:"78425dba3dd486d9acfb2bb04276b7a908db8d99",
  exact_cache_index:input.integration.restore_cache,
  cache_counts:{physical_required:1044,cached:560,uncached:484,bundles:33,cached_original_bytes:213574344,static_dependency_body_GETs:518},
  request_count_scope:"Index plus33 carriers plus484 uncovered physical bodies only; excludes runtime/control/publication and does not predict available quota or duration.",
  raw_part_objects:4,packed_transport_objects:96,
  covered_missing_or_corrupt_policy:"FAIL_CLOSED_WITHOUT_FALLBACK_GET",
  uncovered_policy:"UNCHANGED_ORIGINAL_API_QUOTA_AND_GIT_SIZE_SHA256_VALIDATION",
  independent_concurrency_group:old.activation_preflight.independent_concurrency_group,
  infrastructure_minutes:old.activation_preflight.infrastructure_minutes,
  per_proof_limits_unchanged:true,source_modules:1,principal_endpoints:1,
  new_candidate_interval:{start:1088,count:1024,end_exclusive:2112},
  finite_index_credit:0,actual_native_invocations:0,accepted_calibration_repeat:0,
  original_artifact_requests:0,old_compile:0,old_replay:0,
  currently_active_fixed3_controls_not_modified:input.fixed3_pins,
  execution_owner:"Root",control_review_pending:true,activation_authorized_here:false,
  full_D6_or_HeadRigid7_not_claimed:true,P196:"UNRESOLVED"
 };
 const changed=Object.keys(plan).filter(k=>!(k in old)||!same(plan[k],old[k]));
 check("exact_seven_plan_fields",same([...changed].sort(),["restore_plan","restored_modules","restored_files","restored_bytes","controller","restore_cache","activation_preflight"].sort()));
 const reverted=JSON.parse(JSON.stringify(plan));
 for(const k of changed){if(k in old)reverted[k]=old[k];else delete reverted[k];}
 check("whole_plan_inverse",JSON.stringify(reverted)+"\n"===before);
 for(const k of Object.keys(old).filter(k=>!changed.includes(k)))check("unchanged_plan_field:"+k,same(plan[k],old[k]));
 check("native_limits_exact",{...plan.limits}.address_space_bytes===8589934592&&plan.limits.cpu_seconds===1200&&plan.limits.wall_seconds===1260&&plan.limits.proof_threads===1&&plan.limits.proof_cpus===1);
 check("native_allowed_axioms",same(plan.allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 check("job245_unchanged",plan.limits.job_minutes===245);
 check("scope_original_one_group",same(plan.groups,old.groups));
 const plan_text=JSON.stringify(plan)+"\n",plan_pin=U.textPin(plan_text);
 const regex=/CONTROL_PINS_JSON=r'''([^\n]+)'''/;
 const bm=input.old_bootstrap.match(regex),wm=input.old_workflow.match(regex);
 check("baseline_pin_literals_present",!!bm&&!!wm&&bm[1]===wm[1]);
 const priorPins=JSON.parse(bm[1]);
 check("baseline_actual_bootstrap_pins",same(priorPins,JSON.parse(input.original_bootstrap_receipt).controls));
 const nextPins={"plan.json":pinAlias(plan_pin),"controller.py":plan.controller,"gate.py":plan.gate};
 const oldLiteral="CONTROL_PINS_JSON=r'''"+bm[1]+"'''",newLiteral="CONTROL_PINS_JSON=r'''"+JSON.stringify(nextPins)+"'''";
 const once=(s,a,b,name)=>{check(name,s.split(a).length===2);return s.replace(a,b);};
 const bootstrap=once(input.old_bootstrap,oldLiteral,newLiteral,"one_bootstrap_pin_literal");
 check("whole_bootstrap_inverse",bootstrap.replace(newLiteral,oldLiteral)===input.old_bootstrap);
 const envBefore="P196_PLAN_SHA256: '"+U.textPin(before).sha256+"'";
 const envAfter="P196_PLAN_SHA256: '"+plan_pin.sha256+"'";
 let workflow=once(input.old_workflow,envBefore,envAfter,"one_workflow_env_hash");
 workflow=once(workflow,oldLiteral,newLiteral,"one_workflow_control_pin_literal");
 check("whole_two_group_workflow_inverse",workflow.replace(newLiteral,oldLiteral).replace(envAfter,envBefore)===input.old_workflow);
 const lines=workflow.split("\n"),start=lines.indexOf("          #!/usr/bin/env python3"),end=lines.findIndex((x,i)=>i>start&&x==="          PY");
 check("embedded_bootstrap_bounds",start>=0&&end>start);
 check("complete_embedded_bootstrap_exact",lines.slice(start,end).map(x=>x.slice(10)).join("\n")+"\n"===bootstrap);
 check("all_bootstrap_indents",lines.slice(start,end).every(x=>x.startsWith("          ")));
 check("old_concurrency_unchanged",workflow.includes("group: e8-root190-d6-first1088-exclusive\n"));
 check("noncancelling",workflow.includes("cancel-in-progress: false\n"));
 check("one_group",workflow.includes("cohort: [d6first1088]\n")&&workflow.includes("max-parallel: 1\n"));
 check("workflow_timeouts_unchanged",same(workflow.match(/timeout-minutes: [0-9]+/g),input.old_workflow.match(/timeout-minutes: [0-9]+/g)));
 check("limits_sum_under_job",65+75+90+5+3===238&&238<245);
 const commands=s=>s.split("\n").filter(x=>x.includes('python3 "$P196_ROOT/controls/controller.py"'));
 check("three_native_driver_commands_unchanged",commands(workflow).length===3&&same(commands(workflow),commands(input.old_workflow)));
 check("cache_index_and_receipt_backup",workflow.includes("${{ env.P196_ROOT }}/*.json"));
 check("quota_jsonl_backup",workflow.includes("${{ env.P196_ROOT }}/API_QUOTA_WAIT.jsonl"));
 check("no99_cache_selected",!plan_text.includes("7e56048e1f926c2bc4f4beca4273748c5ab0980f")&&!plan_text.includes("31c98c570e90093b0c75967a453ed8a78121e4a0"));
 const response_bounds=Object.entries(nextPins).map(([name,p])=>({name,source_bytes:p.bytes,bounded_API_response:4*Math.ceil(p.bytes/3)+Math.ceil((4*Math.ceil(p.bytes/3))/60)+4096}));
 for(const row of response_bounds)check("bootstrap_response_bound:"+row.name,row.bounded_API_response<1048576,row);
 check("python_literal_no_triple_quote",!JSON.stringify(nextPins).includes("'''"));
 check("pinned_controller_not_source_rewritten",U.textPin(input.controller).git_blob===plan.controller.git_blob_sha);
 const inverses={
  plan_fields:changed.map(field=>({field,old_present:field in old,old_value:old[field]??null,new_value:plan[field]})),
  bootstrap:[{old:oldLiteral,new:newLiteral,count:1}],
  workflow:[{old:envBefore,new:envAfter,count:1},{old:oldLiteral,new:newLiteral,count:1}],
  whole_plan_inverse:true,whole_bootstrap_inverse:true,whole_workflow_inverse:true
 };
 const sourceEntry=plan.activation_preflight.required_activation_source_entry;
 const activation_entries=[
 {path:".github/workflows/research-e8-root190-hosted.yml",mode:"100644",type:"blob",sha:U.textPin(workflow).git_blob},
 {path:"research/ci/e8_root190_hosted_v1/plan.json",mode:"100644",type:"blob",sha:plan_pin.git_blob},
 {path:"research/ci/e8_root190_hosted_v1/controller.py",mode:"100644",type:"blob",sha:plan.controller.git_blob_sha},
 {path:"research/ci/e8_root190_hosted_v1/gate.py",mode:"100644",type:"blob",sha:plan.gate.git_blob_sha},
 sourceEntry
 ];
 check("five_exact_required_activation_entries",activation_entries.length===5&&new Set(activation_entries.map(x=>x.path)).size===5);
 return {plan,plan_text,plan_pin,workflow,workflow_pin:U.textPin(workflow),bootstrap,bootstrap_pin:U.textPin(bootstrap),checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),inverses,response_bounds,activation_entries};
}