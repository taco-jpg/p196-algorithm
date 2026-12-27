(function checkFourGate(input, hash) {
 "use strict";
 const F=input.files, rows=input.rows.slice().sort((a,b)=>a.path.localeCompare(b.path)), checks=[], names=new Set();
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const check=(name,ok)=>{if(names.has(name))throw Error("Duplicate check "+name);names.add(name);checks.push({name,passed:!!ok});};
 const body=p=>{if(typeof F[p]!=="string")throw Error("Missing DATA body "+p);return F[p];};
 const json=p=>JSON.parse(body(p)), fingerprints=new Map(); const fp=p=>{if(!fingerprints.has(p))fingerprints.set(p,hash(body(p)));return fingerprints.get(p);};
 const byPath=new Map(rows.map(r=>[r.path,r]));
 const pins=json("gate_pins.json"), requirements=json("CONTROL_REVIEW_REQUIREMENTS.json");
 const old=json("prior/five_actual/gate_pins.json"), oldManifest=json("prior/five_actual/accepted_imports.json");
 const manifest=json("accepted_imports.json"), closure=json("EXACT_SOURCE_CLOSURE.json");
 const controller=body("run_gate.py"), workflow=body("WORKFLOW.yml");
 const oldController=body("prior/five_actual/run_gate.py"), oldWorkflow=body("prior/five_actual/WORKFLOW.yml");
 const scope={accepted_inputs:48,new_modules:4,new_endpoints:4,native_stages:12};
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 check("complete_current_path_uniqueness",byPath.size===rows.length);
 check("current_file_pin_approval_counts",requirements.current_file_count===rows.length&&requirements.pin_count===rows.length-1&&requirements.immutable_approval_count===rows.length-2);
 check("operative_pin_path_set",same(Object.keys(pins.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
 for(const r of rows){
  check("git_row/"+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1));
  if(r.path!=="gate_pins.json")check("operative_pin/"+r.path,pins.files[r.path]===r.sha256);
 }
 for(const p of Object.keys(F).sort()){
  if(["gate_pins.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json","CURRENT_DATA_CHECKS.json","CURRENT_DATA_INPUT_RECIPE.json"].includes(p))continue;
  const r=byPath.get(p),a=fp(p);
  check("whole_input/"+p,!!r&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1);
 }
 const originals=json("ACTUAL47_BASELINE_ROWS.json"),preservation=json("ACTUAL47_BASELINE_PRESERVATION.json");
 const oldRows=Array.isArray(originals)?originals:originals.rows;
 check("actual47_count_and_tree",oldRows.length===2497&&preservation.files.length===2497&&preservation.baseline_packet_tree==="8ae6adf0284e4b253c8cdbe2bc3d8fdc6eecf751"&&preservation.baseline_commit==="ffda28338edc3a97118b97b9b44aa9757c2832b5");
 check("old_pin_exact_count",Object.keys(old.files).length===2496);
 const oldBy=new Map(oldRows.map(r=>[r.path,r])),preserved=new Map(preservation.files.map(r=>[r.original_path,r]));
 check("preservation_exact_old_paths",same([...oldBy.keys()].sort(),[...preserved.keys()].sort()));
 for(const r of oldRows){
  const p=preserved.get(r.path),current=byPath.get(p?.current_path);
  check("baseline_identity/"+r.path,!!p&&!!current&&same({mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1},{mode:current.mode,bytes:current.bytes,sha256:current.sha256,git_blob_sha1:current.git_blob_sha1})&&p.sha256===r.sha256);
  check("baseline_pin_authority/"+r.path,r.sha256===(r.path==="gate_pins.json"?fp("prior/five_actual/gate_pins.json").sha256:old.files[r.path])&&[r.path,"prior/five_actual/"+r.path].includes(p?.current_path));
 }
 check("preservation_counts",preservation.unchanged_paths===preservation.files.filter(r=>r.original_path===r.current_path).length&&preservation.exact_overwritten_copies===preservation.files.filter(r=>r.original_path!==r.current_path).length);
 check("disabled_current_scope",pins.enabled===false&&same(pins.new_scope,scope)&&same(requirements.scope,scope)&&pins.schema==="p196-r64-eight18-twelfth-fourteenth-repair-native-v1");
 check("unchanged_limits_runtime_toolchain",same(pins.limits,limits)&&same(pins.limits,old.limits)&&same(pins.runtime,old.runtime)&&pins.toolchain===old.toolchain&&pins.toolchain==="leanprover/lean4:v4.19.0");
 check("runtime_record_counts",pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_entry_count===5145&&pins.runtime.inventory_regular_file_count===4672&&pins.runtime.inventory.sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 const expectedStatus="PASS_EIGHT18_TWELFTH_FOURTEENTH_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE";
 check("strict_current_review_status",requirements.required_approval_status===expectedStatus&&controller.includes('review.get("status") == "'+expectedStatus+'"'));
 check("pending_review_no_self_approval",json("INDEPENDENT_CONTROL_REVIEW.json").status!==expectedStatus&&json("READINESS.json").current_control_review===null);
 check("exact_control_descriptor",same(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===pins.files["INDEPENDENT_CONTROL_REVIEW.json"]);
 check("eighteen_code_hashes",requirements.approved_code_files.length===18&&Object.keys(requirements.approved_code_sha256).length===18);
 for(const p of requirements.approved_code_files)check("code_pin/"+p,requirements.approved_code_sha256[p]===pins.files[p]&&controller.includes('"'+p+'"'));
 check("source_authority_count",Object.keys(pins.source_authorities).length===4);

 for(const pair of [["CURRENT_CONTROLLER_DELTA.json",oldController,controller,15],["CURRENT_WORKFLOW_DELTA.json",oldWorkflow,workflow,9]]){
  const [file,before,after,count]=pair,d=json(file);let forward=before,reverse=after;
  check("delta_groups/"+file,d.groups.length===count&&d.whole_inverse_exact===true);
  check("delta_full_identity/"+file,same(hash(before),d.before)&&same(hash(after),d.after));
  for(let i=0;i<d.groups.length;i++){const g=d.groups[i];check("forward_count/"+file+"/"+i,forward.split(g.before).length-1===g.count);forward=forward.split(g.before).join(g.after);check("span_hash/"+file+"/"+i,same(hash(g.before),g.before_identity)&&same(hash(g.after),g.after_identity));}
  for(const [i,g]of d.groups.slice().reverse().entries()){check("inverse_count/"+file+"/"+i,reverse.split(g.after).length-1===g.count);reverse=reverse.split(g.after).join(g.before);}
  check("whole_forward/"+file,forward===after);check("whole_inverse/"+file,reverse===before);
 }
 const configDelta=json("CURRENT_CONFIG_DELTA.json"),noFiles=p=>Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files"));
 let configForward=JSON.parse(JSON.stringify(noFiles(old))),configReverse=JSON.parse(JSON.stringify(noFiles(pins)));
 for(const g of configDelta.groups){check("config_before/"+g.field,(g.field in configForward)===g.before_present&&same(g.before_present?configForward[g.field]:null,g.before));if(g.after_present)configForward[g.field]=g.after;else delete configForward[g.field];}
 for(const g of configDelta.groups.slice().reverse()){check("config_after/"+g.field,(g.field in configReverse)===g.after_present&&same(g.after_present?configReverse[g.field]:null,g.after));if(g.before_present)configReverse[g.field]=g.before;else delete configReverse[g.field];}
 check("configuration_full_inverse",same(configForward,noFiles(pins))&&same(configReverse,noFiles(old))&&configDelta.group_count===16);
 const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
 check("native_unit_exact3921",native(controller)===native(oldController)&&hash(native(controller)).bytes===3921&&hash(native(controller)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const claim=json("ACTUAL_NATIVE_CLAIM.json");
 check("genuine_fence4_snapshot",claim.task.taskId==="p196-r64-eight18-twelfth-fourteenth-repair-native-48-4-4"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===4&&claim.task.updatedAt===1798319223746&&claim.task.expiresAt===1798320123746&&claim.task.status==="active"&&claim.task.resultEventId===null);
 check("strict_fence4_guard",pins.native_task_fence===4&&controller.includes('claim["fence"] == pins.get("native_task_fence") == 4')&&claim.snapshot_not_live_lease_assertion===true);
 const amendment=json("FENCE3_AUTHORITY_AMENDMENT.json");
 check("fence_only_controller_inverse",body(amendment.intermediate_controller_file).split(amendment.controller_exact_change.after).join(amendment.controller_exact_change.before)===body("prior/fence2_early/run_gate.py"));
 for(const r of amendment.historical_files)check("fence2_history/"+r.path,same(fp("prior/fence2_early/"+r.path),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}));
 check("disabled_guard_preserved",controller.includes('if pins.get("enabled") is not True:\n        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)\n        return 2'));
 check("no_accepted_proof_target",pins.targets.length===4&&!pins.targets.some(t=>t.module.endsWith("ZeroTwelfthSeven")));
 const priorReview=json("prior/five_actual/INDEPENDENT_CONTROL_REVIEW.json");
 check("actual_prior_control_authority",fp("prior/five_actual/INDEPENDENT_CONTROL_REVIEW.json").sha256==="dddcc17a5a4641fc0ac27693b37f7161c7956838a8b2c4cc9c7e4759faf5d8df"&&priorReview.candidate.commit==="73c0bfead61b02d44c4d7fcf568e43d5405b7e1b"&&priorReview.status==="PASS_EIGHT18_SEVEN_FOURTEENTH_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE");
 check("prior_complete_immutable_map",same(priorReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(old.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 check("prior_scope_limits",same(priorReview.approved_scope,old.new_scope)&&same(priorReview.approved_limits,old.limits)&&old.new_scope.accepted_inputs===47&&old.new_scope.new_modules===5);
 check("operative_original47_records",same(manifest.imports.slice(0,47),oldManifest.imports)&&manifest.imports.length===48);
 check("operative_original_providers",same(manifest.providers,oldManifest.providers));
 const changed=new Set(["purpose","accepted_roots","imports","authority","seven_extension_authority"]);
 check("operative_original_context",same(Object.fromEntries(Object.entries(manifest).filter(([k])=>!changed.has(k))),Object.fromEntries(Object.entries(oldManifest).filter(([k])=>!changed.has(k)))));
 check("resolver_manifest_schema",manifest.schema==="p196-r71-global-accepted-provider-manifest-v1"&&manifest.enabled===true&&manifest.pending_roots.length===0&&manifest.pending_producers.length===0&&manifest.context_conflicts.length===0);
 for(let i=0;i<47;i++){const a=manifest.imports[i],b=oldManifest.imports[i];check("accepted47_source_object_context/"+i,same(a,b));}
 const component=json("SEVEN_ACCEPTED_COMPONENT.json"),adapter=json("SEVEN_PROVIDER_ADAPTER.json"),sourceInputs=json("current_repair/INPUT_BINDINGS.json"),seven=manifest.imports[47];
 check("current_seven_row_exact",same(seven,component.row)&&same(adapter.operative_record,seven)&&same(adapter.original_source_record,component.raw_source_record)&&same(component.raw_source_record,sourceInputs.accepted_records[47]));
 const raw=component.raw_source_record;
 check("three_explicit_resolver_aliases",same(seven,{...raw,source:{...raw.source,git_blob:raw.source.git_blob_sha1,original_mode:raw.source.original_zip_mode},object:{...raw.object,git_blob:raw.object.git_blob_sha1}})&&adapter.original47_records_or_providers_changed===false&&adapter.resolver_unchanged===true);
 const sourceInterface=json("SOURCE_INPUT_INTERFACE.json");
 check("source_operative_row46_interface",same(sourceInputs.accepted_records.slice(0,46),oldManifest.imports.slice(0,46))&&same(sourceInterface.source_zero_tail_record,sourceInputs.accepted_records[46])&&same(sourceInterface.operative_zero_tail_record,oldManifest.imports[46]));
 for(const role of ["module","imports","source","object"])check("same_row46_product/"+role,same(sourceInputs.accepted_records[46][role],oldManifest.imports[46][role]));
 check("source_genuine_same_zero_tail_admission",sourceInputs.accepted_records[46].original_acceptance.commit==="737e1e0ed6a7d3c3aa5d3bbeed31aba769ee442d"&&sourceInputs.accepted_records[46].original_acceptance.commit===oldManifest.imports[46].original_acceptance.commit);

 const schemaCorrection=json("CURRENT_ACCEPTANCE_SCHEMA_CORRECTION.json");
 check("current_integer_admission_guard",controller.includes('acceptance["accepted_modules"] == 1')&&controller.includes('acceptance["accepted_endpoints"] == 1')&&controller.includes('[t["module"] for t in acceptance["targets"]] == [name]')&&controller.includes('[e for t in acceptance["targets"] for e in t["endpoints"]] == [endpoint]'));
 check("exact_admission_guard_inverse",controller.replace(schemaCorrection.controller_change.after,schemaCorrection.controller_change.before)===body(schemaCorrection.controller_change.before_file));
 check("failed_data_history_preserved",fp(schemaCorrection.failed_data_report.file).sha256===schemaCorrection.failed_data_report.sha256&&json(schemaCorrection.failed_data_report.file).failed===3);

 const acceptance=json("accepted_seven/ROOT_NATIVE_ACCEPTANCE.json"),run=json("accepted_seven/run.json"),admitted=acceptance.targets[0],actual=run.targets[0];
 check("genuine_seven_admission_hash",fp("accepted_seven/ROOT_NATIVE_ACCEPTANCE.json").sha256==="76698ca876b09e815f42ac4c479d9579be658dbf1e89139eb18a81d2e8a8c51f"&&acceptance.status==="GENUINE_ROOT_ORIGINAL_NATIVE_PREFIX_ADMISSION");
 check("seven_acceptance_boundary",acceptance.accepted_inputs_before===47&&acceptance.branch_closure_count_after===48&&acceptance.global_union_count_claimed===false&&acceptance.accepted_modules===1&&acceptance.accepted_endpoints===1&&same(acceptance.targets.map(t=>t.module),[seven.module])&&same(acceptance.targets.flatMap(t=>t.endpoints),admitted.endpoints));
 check("original_failed_aggregate_preserved",run.status==="failed"&&run.scope.accepted_inputs===47&&run.scope.new_modules===5&&run.native_processes_started===4&&run.native_launch_attempts===4&&run.targets.length===1&&run.stages.length===4);
 check("original_attempt_identity",acceptance.original_run.run===51995445634&&acceptance.original_run.job===160763127793&&acceptance.original_run.attempt===1&&run.source_commit==="ffda28338edc3a97118b97b9b44aa9757c2832b5"&&run.pins_sha256===fp("prior/five_actual/gate_pins.json").sha256);
 check("original_counters_unchanged",acceptance.original_run.log_attempts===1&&acceptance.original_run.artifact_attempts===0&&run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.version_probes===0&&run.canonical_activation===false);
 check("original_unknowns_and_modes",acceptance.original_compiler_binary_sha256===null&&acceptance.original_full_std_inventory===null&&run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&admitted.object.original_zip_mode===420&&admitted.object.mode==="100644");
 check("custody_scope_honest",acceptance.original_selected_custody.commit==="55a1974406bc41c354db7e4a15c6d0ebf742566c"&&acceptance.original_selected_custody.selected_members===18&&acceptance.original_selected_custody.full_archive_custody===false);
 check("same_original_seven_object",actual.object_sha256===admitted.object.sha256&&admitted.object.sha256==="d00b627f507d801d439ee9ab4004214d846dd3f13c017968f4ce9896f0a32b7f"&&seven.object.git_blob==="a1abae0f49e75e701353fc601b1288f2aafe11b5"&&seven.object.bytes===1721120);
 check("source_and_audit_same_original",actual.source_sha256===admitted.source.sha256&&actual.audit_sha256===admitted.audit.sha256&&admitted.source.sha256===seven.source.sha256);
 check("null_trace_key_preserved",actual.trace_sha256===null&&actual.canonical_replay_key===null&&admitted.trace_sha256===null&&admitted.canonical_replay_key===null&&seven.trace_sha256===null&&seven.canonical_replay_key===null);
 const expectedStages=["compile","official_replay","imported_audit"],objectPath=seven.module.replaceAll(".","/")+".olean";
 for(let i=0;i<3;i++){
  const s=run.stages[i],pc=s.postcheck,log="accepted_seven/"+expectedStages[i]+".log",original=acceptance.exact_native_commands[i];
  check("seven_stage/"+i,s.module===seven.module&&s.stage===expectedStages[i]&&s.status==="passed"&&s.returncode===0&&Object.entries(original).every(([k,v])=>same(s[k],v)));
  check("seven_log/"+i,fp(log).sha256===s.log_sha256&&(i!==1||body(log)===""));
  check("seven_old47_modes/"+i,pc.status==="passed"&&pc.accepted_import_count===47&&pc.actual_link_count===47&&same(pc.restored_objects,{status:"passed",count:47})&&same(pc.failures,[])&&same(pc.mode_failures,[]));
  check("seven_same_object_guard/"+i,same(pc.new_object_hashes,{[objectPath]:admitted.object.sha256}));
  check("seven_runtime5151/"+i,pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&pc.runtime.expected_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&same(pc.runtime.missing,[])&&same(pc.runtime.extra,[])&&same(pc.runtime.changed,[]));
  if(i!==1)check("seven_axioms/"+i,same(body(log).split("depends on axioms: [")[1]?.split("]")[0].split(",").map(x=>x.trim()),["propext","Classical.choice","Quot.sound"])&&!body(log).includes("sorryAx"));
 }
 check("following_zero_failure_preserved",run.stages[3].module===pins.targets[0].module&&run.stages[3].stage==="compile"&&run.stages[3].status==="failed"&&run.stages[3].returncode===1&&run.stages[3].postcheck.status==="passed"&&run.stages[3].log_sha256==="e09a8a55111f63eff6e70b0503c5d9f2feb1168deae579a1f00dee0acffe7839");
 check("no_other_prefix_admission",acceptance.excluded_target.status==="FAILED_COMPILE_NOT_ACCEPTED"&&acceptance.unattempted_targets.length===3&&acceptance.unattempted_targets.every(r=>r.status==="NOT_ATTEMPTED_NOT_ACCEPTED"&&r.native_stages===0&&r.object===null));
 const sevenSource=body("accepted_seven/Source.lean.txt"),sevenAudit=body("accepted_seven/FullTypeAudit.lean.txt");
 check("seven_full_original_type",sevenSource.split("theorem "+admitted.endpoints[0].split(".").pop())[1].split(" := by")[0]===admitted.full_public_type&&sevenAudit.split("\nexample")[1].split(" :=")[0]===admitted.full_audit_type);
 for(const [role,p]of [["source","accepted_seven/Source.lean.txt"],["audit","accepted_seven/FullTypeAudit.lean.txt"],["object","accepted_seven/OuterElevenTenEightEighteenZeroTwelfthSeven.olean"]]){
  const spec=admitted[role],r=byPath.get(p);check("seven_original_product/"+role,!!r&&r.sha256===spec.sha256&&r.git_blob_sha1===spec.git_blob_sha1&&r.bytes===spec.bytes&&r.mode===spec.mode);
 }
 const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),targetGraph=Object.fromEntries(pins.targets.map(t=>[t.module,t.source_imports]));
 check("exact_current_graph",same(closure.accepted_graph,graph)&&same(closure.target_graph,targetGraph)&&same(closure.graph,{...graph,...targetGraph}));
 check("exact_closure_counts",Object.keys(graph).length===48&&Object.keys(closure.graph).length===52&&closure.total_nodes===52&&closure.accepted_inputs===48&&closure.pending_inputs===0&&closure.new_modules===4&&closure.endpoints===4&&closure.native_stages===12);
 let projectEdges=0,stdEdges=0;for(const ds of Object.values(closure.graph))for(const d of ds){if(d.startsWith("P196."))projectEdges++;else if(d==="Std")stdEdges++;else check("unexpected_standard/"+d,false);}
 check("project_std_edges",projectEdges===88&&stdEdges===5&&closure.project_edges===88&&closure.standard_edges===5);
 const available=new Set(Object.keys(graph));for(const [i,t]of pins.targets.entries()){check("ordered_new_dependency/"+i,t.source_imports.every(n=>available.has(n)||n==="Std"));available.add(t.module);}
 const reached=new Set(),active=new Set();function visit(n){if(n==="Std")return;if(active.has(n)||!(n in closure.graph))throw Error("Closure cycle or missing "+n);if(reached.has(n))return;active.add(n);closure.graph[n].forEach(visit);active.delete(n);reached.add(n);}pins.targets.forEach(t=>visit(t.module));check("no_extra_accepted_inputs",reached.size===52);

 const contracts=json("TARGET_CONTRACTS.json").targets,endpoints=json("ENDPOINTS.json").endpoints;
 check("four_contracts_and_endpoints",contracts.length===4&&endpoints.length===4&&same(contracts.map(x=>x.module),pins.targets.map(x=>x.module)));
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 for(let i=0;i<4;i++){
  const t=pins.targets[i],c=contracts[i],e=endpoints[i],a=pins.source_authorities[t.module],review=json(a.file),pub=json(a.public_file);
  const source=body(t.source_file),audit=body(t.audit_file),marker="theorem "+t.endpoints[0].split(".").pop();
  check("current_exact_source/"+i,fp(t.source_file).sha256===t.source_sha256&&fp(t.source_file).bytes===t.source_bytes&&source===body("current_repair/"+t.source_file));
  check("current_exact_audit/"+i,fp(t.audit_file).sha256===t.audit_sha256&&fp(t.audit_file).bytes===t.audit_bytes&&audit===body("current_repair/"+t.audit_file)&&fp(t.audit_file).sha256===old.files[t.audit_file]);
  check("current_source_review_body/"+i,fp(a.file).sha256===a.sha256&&fp(a.file).bytes===a.bytes&&body(a.file)===body("current_repair/reviews/"+c.name+"/INDEPENDENT_SOURCE_REVIEW.json"));
  check("current_real_schema/"+i,review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="843d9f45c944cba4fdb0f9b76717e162a21fe8a8"&&review.module===t.module&&review.endpoint===t.endpoints[0]&&same(review.exact_source_scope,{new_modules:1,endpoints:1}));
  check("current_real_scope_and_admission/"+i,review.native_acceptance===false&&review.static_verification.check_count===1857&&same(review.shared_chain_scope,{accepted_inputs:48,new_modules:4,endpoints:4,prospective_native_stages:12})&&review.current_accepted_boundary.seven_restore_only===true&&review.current_accepted_boundary.seven_admission==="8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7");
  check("review_product_identity/"+i,review.source.sha256===t.source_sha256&&review.source.bytes===t.source_bytes&&review.audit.sha256===t.audit_sha256&&review.audit.bytes===t.audit_bytes&&a.review_commit==="020145166ecd658765efa40cfcab9c79aef8c172");
  check("original17_14_five/"+i,review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5&&pub.original_binders===17&&pub.original_premises===14&&pub.conclusion_implications===5);
  check("unique_literal_extraction/"+i,source.split(marker).length===2&&audit.split("\nexample\n").length===2);
  const literal=source.split(marker)[1].split(" := by")[0],auditType=audit.split("\nexample")[1].split(" :=")[0],telescope=literal.split(" :\n")[0];
  check("complete_source_type/"+i,literal===review.complete_source_type&&literal===pub.complete_source_type&&literal===e.literal_type&&literal.startsWith("\n")&&!literal.startsWith("\n\n"));
  check("complete_audit_type/"+i,auditType===review.complete_literal_audit_type&&auditType===pub.complete_literal_audit_type&&auditType===e.audit_literal_type&&auditType.startsWith("\n")&&!auditType.startsWith("\n\n"));
  check("same_public_telescope/"+i,telescope===review.public_telescope&&telescope===pub.public_telescope&&telescope===e.public_telescope&&auditType.split(" :\n")[0]===telescope);
  check("literal_type_hashes/"+i,hash(literal).sha256===e.literal_type_sha256&&hash(auditType).sha256===e.audit_literal_type_sha256);
  check("current_imports/"+i,same(imports(source),t.source_imports)&&same(imports(audit),[t.module]));
  check("actual_compile_stdout_contract/"+i,[...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].length===c.compile_print_axioms&&c.compile_print_axioms===(i<2?0:1));
  check("full_audit_axiom_contract/"+i,same([...audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[t.audit_print_names[t.endpoints[0]]])&&c.audit_print_axioms===1);
 }
 const graft=json("CURRENT_REPAIR_GRAFT.json"),repairRows=json("CURRENT_REPAIR_BODY_BINDINGS.json").rows;
 check("complete191_review_graft",graft.source_commit==="843d9f45c944cba4fdb0f9b76717e162a21fe8a8"&&graft.source_review_commit==="020145166ecd658765efa40cfcab9c79aef8c172"&&graft.packet_tree==="db9d79d9ca8f573fcc7004c6d7963b0be3a5ef20"&&graft.files===191&&repairRows.length===191);
 for(const r of repairRows){const a=byPath.get("current_repair/"+r.path);check("current_repair_identity/"+r.path,!!a&&r.mode===a.mode&&r.bytes===a.bytes&&r.sha256===a.sha256&&r.git_blob_sha1===a.git_blob_sha1);}
 const authority=json("CURRENT_AUTHORITY_BINDINGS.json");
 for(const group of ["original_selected","root_admission"]){for(const r of authority[group].rows){const a=byPath.get(authority[group].current_prefix+r.path.replace(/^(?:selected|admission)\//,""));check("authority_identity/"+group+"/"+r.path,!!a&&a.mode===r.mode&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1);}}
 const handoff=json("ACCEPTED48_HANDOFF.json");
 check("exact48_handoff",handoff.original47_manifest_sha256===fp("prior/five_actual/accepted_imports.json").sha256&&handoff.accepted48_manifest_sha256===fp("accepted_imports.json").sha256&&handoff.new_consumers_accepted===false&&handoff.original47_records_and_providers_unchanged===true&&handoff.root_seven_acceptance_commit==="8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7");
 check("operative_closure_binding",same(pins.closure,{file:"accepted_imports.json",sha256:fp("accepted_imports.json").sha256,expected_import_count:48}));
 const deltaSource=json("current_repair/SOURCE_DELTA.json");
 check("observed_vs_static_source_repairs",deltaSource.groups.length===24&&deltaSource.groups.filter(x=>x.target==="zero").length===17&&deltaSource.groups.filter(x=>x.target!=="zero").every(x=>x.kind.startsWith("preventative_")));

 const wd=json("CURRENT_WORKFLOW_DELTA.json"),cacheGroup=wd.groups.find(g=>g.label==="seven_original_source_object_cache_preseed"),cache=cacheGroup.after.slice(1,-cacheGroup.before.length);
 check("cache_unit_exact6051",hash(cache).bytes===6051&&hash(cache).sha256==="ad6e54a32e29621696dd0c21c35cb5ab8c1ecf503f8ef66b703251544516e64a"&&workflow.includes(cache));
 const expectedText=cache.split("SEVEN_EXPECTED = json.loads(r'''")[1].split("''')")[0],expected=JSON.parse(expectedText);
 check("cache_exact_saved_providers",same(expected,{source:seven.source,object:seven.object}));
 for(const token of ['matches[0][0] == 47','os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW','os.fchmod(output.fileno(), 0o444)','output.flush()','os.fsync(output.fileno())','actual == raw','previous[old_spec["sha256"]]','{p.name for p in payloads.iterdir()} ==','"new_provider_requests": 0','"native_processes_started": 0'])check("cache_contract/"+token,cache.includes(token));
 check("cache_bound_only_source_object",cache.includes('for role in ("source", "object")')&&!cache.includes("urlopen")&&!cache.includes("subprocess"));
 const projection=wd.projection;
 check("exact27_projection_rows",Object.keys(projection).length===27);
 for(const t of pins.targets){
  const short=t.module.split(".").pop(),prefix="r64-eight18-twelfth-fourteenth-repair-native/";
  check("projection_source/"+short,same(projection[prefix+"lean/"+t.module.replaceAll(".","/")+".lean"],{bytes:t.source_bytes,sha256:t.source_sha256}));
  check("projection_audit/"+short,same(projection[prefix+"lean/Audits/"+short+".lean"],{bytes:t.audit_bytes,sha256:t.audit_sha256}));
 }
 check("seven_not_new_object_projection",!Object.keys(projection).some(p=>p.includes("ZeroTwelfthSeven.olean")));
 const allowed=workflow.match(/allowed_objects=(\{[^\n]+\})/);
 check("four_new_object_allowlist",!!allowed&&pins.targets.every(t=>allowed[1].includes(t.module.replaceAll(".","/")+".olean"))&&(allowed[1].match(/\.olean/g)||[]).length===4);
 check("projection_bounds_and_outer_limit",wd.outer_minutes===360&&workflow.includes("timeout-minutes: 360")&&json("OUTPUT_AND_PRESERVATION_POLICY.json").projection_bound_bytes===16777216);
 check("strict_unchanged_flags",native(controller).includes('flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]'));
 check("first_failure_stop_and_partial_retention",native(controller).includes('if row["returncode"] != 0:\n                raise RuntimeError("Actual stage failure: " + label)')&&native(controller).includes('objects[new_object] = digest(path)')&&native(controller).includes('record["targets"].append'));
 check("restore_failure_propagation",controller.includes('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"'));
 check("mode_runtime_failure_propagation",controller.includes('if result["mode_failures"]:\n            result["status"] = "failed"')&&controller.includes('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'));
 check("same_object_replay_and_audit",native(controller).includes('need(digest(obj) == same_hash, "Same-object replay identity changed")')&&native(controller).includes('need(digest(obj) == same_hash, "Same-object imported audit identity changed")'));
 check("exact_completion12",controller.includes('len(record["targets"]) == 4')&&controller.includes('len(record["stages"]) == 12')&&controller.includes('record["native_processes_started"] == 12'));
 check("mandatory_workflow_preflight",workflow.includes("--check")&&workflow.includes("run_gate.py"));
 const omitted=rows.filter(r=>r.path!=="gate_pins.json"&&(r.path.endsWith(".olean")||r.path.endsWith(".pyc")||r.path.endsWith(".pyo")||r.path.split("/").includes("__pycache__"))).map(r=>r.path).sort(),pinModel=json("PIN_EXPORT_DATA_MODEL.json");
 check("actual_pin_export_model",same(pinModel.omitted_paths,omitted)&&pinModel.all_pin_rows_checked===Object.keys(pins.files).length&&pinModel.omitted_pin_rows===omitted.length&&pinModel.present_pin_rows+pinModel.omitted_pin_rows===pinModel.all_pin_rows_checked&&pinModel.archive_execution===0&&pinModel.native_execution===0);
 check("original_roots_not_exported_claim",workflow.includes("'old_import_roots_exported':False")&&workflow.includes("'provider_cache_exported':False")&&workflow.includes("'runtime_binary_archive_exported':False"));
 const exclusions=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"];
 for(const p of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){
  const m=json(p);
  check("manifest_exclusion/"+p,same(m.excluded,exclusions));
  const expected=rows.filter(r=>!exclusions.includes(r.path)).map(r=>({path:r.path,mode:r.mode,bytes:r.bytes,git_blob_sha1:r.git_blob_sha1,sha256:r.sha256}));
  check("complete_manifest_rows/"+p,same(m.rows,expected));
 }
 check("current_historical_manifest_qualification",preservation.historical_source_manifest_qualification!==undefined&&body("PREPARATION_NOTES.md").includes("historical snapshot"));
 check("source_only_until_native",json("CURRENT_REPAIR_BINDING.json").new_native_acceptance===null&&json("READINESS.json").new_native_attempts===0&&json("FINALIZATION_CONTRACT.json").old_accepted_proof_processes===0);
 const failed=checks.filter(r=>!r.passed).length;
 return {schema:1,status:failed?"FAIL_AUTHOR_DATA":"PASS_AUTHOR_DATA_ONLY_UNEXECUTED",check_count:checks.length,failed,current_rows:rows.length,whole_text_inputs:Object.keys(F).length,scope,checks,execution:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,model:0,original_provider:0,ref:0},qualification:"Pure string/JSON/hash/graph verification. Actual detached Git readback and genuine independent controls review remain separate; no native acceptance is inferred."};
})

