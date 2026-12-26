function verifyFourthPruningFifth51Gate(files,H) {
 const records=[],failed=[],ids=new Set(),eq=(a,b)=>H.canon(a)===H.canon(b);
 const ck=(id,value)=>{if(ids.has(id))throw Error("Duplicate DATA predicate "+id);ids.add(id);const passed=!!value;records.push({id,passed});if(!passed)failed.push(id);return passed;};
 const j=p=>{if(typeof files[p]!=="string")throw Error("Missing required whole DATA body "+p);return JSON.parse(files[p]);};
 const pin=p=>H.pins(files[p]),scope={accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9};
 try {
  const pins=j("gate_pins.json"),req=j("CONTROL_REVIEW_REQUIREMENTS.json"),meta=j("AUTHOR_BASELINE_BINDINGS.json"),recipe=j("AUTHOR_DATA_INPUT_RECIPE.json");
  const map=j("BODY_BINDINGS.json"),map2=j("SOURCE_MANIFEST.json"),excluded=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"];
  ck("map_exact_alias",eq(map,map2));ck("map_exact_self_exclusions",eq(map.excluded,excluded));
  const rows={};for(const r of map.rows){ck("map_unique_"+r.path,!rows[r.path]);rows[r.path]=r;ck("map_regular_safe_"+r.path,r.mode==="100644"&&!r.path.startsWith("/")&&!r.path.split("/").some(p=>p===".."||p==="."||p==="")&&!r.path.includes("\\")&&!r.path.toUpperCase().includes("TRANSFER_PRIVATE.JSON"));}
  for(const path of excluded)rows[path]={path,mode:"100644",...pin(path)};
  ck("current_count",Object.keys(rows).length===req.current_file_count);
  ck("pins_exact_count",Object.keys(pins.files).length===req.pin_count&&req.pin_count===req.current_file_count-1&&req.immutable_approval_count===req.current_file_count-2);
  ck("pins_exact_paths",eq(Object.keys(pins.files).sort(),Object.keys(rows).filter(p=>p!=="gate_pins.json").sort()));
  for(const path of Object.keys(pins.files).sort())ck("current_pin_"+path,pins.files[path]===rows[path]?.sha256);
  ck("recipe_order",recipe.current_files[0]==="gate_pins.json"&&eq(recipe.current_files.slice(1),recipe.current_files.slice(1).sort()));
  ck("recipe_actual_text_paths",eq(Object.keys(files),recipe.current_files));
  for(const path of recipe.current_files){const actual=pin(path),r=rows[path];ck("whole_"+path,!!r&&actual.bytes===r.bytes&&actual.sha256===r.sha256&&actual.git_blob_sha1===r.git_blob_sha1);}
  ck("inactive_scope",pins.schema==="p196-r64-fourteen-fourth-pruning-fifth-native-v1"&&pins.enabled===false&&eq(pins.new_scope,scope));
  ck("pending_control_approval",j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW");
  ck("real_descriptor",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===pins.files[pins.control_review.file]);
  ck("requirements",req.schema===1&&req.required_status==="PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(req.scope,scope)&&eq(req.limits,pins.limits)&&eq(req.review_descriptor_keys,["file","sha256"]));
  ck("five_code_bodies",eq(req.code_files,["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original50/run_gate.py"])&&eq(req.approved_code_sha256,Object.fromEntries(req.code_files.map(p=>[p,pins.files[p]]))));
  const bp=j("original50/gate_pins.json"),br=j("original50/INDEPENDENT_CONTROL_REVIEW.json"),baseRows=meta.baseRows,baseMap=Object.fromEntries(baseRows.map(r=>[r.path,r]));
  ck("actual_baseline_count",baseRows.length===2229&&new Set(baseRows.map(r=>r.path)).size===2229&&H.treeFromFiles(baseRows).sha==="f120180957e0ddd5979ce4842c5198f30040f69a");
  ck("actual_baseline_pins",bp.enabled===true&&bp.schema==="p196-r64-fourteen-third-column-native-v1"&&eq(bp.new_scope,{accepted_inputs:50,new_modules:1,new_endpoints:1,native_stages:3})&&pin("original50/gate_pins.json").sha256==="3fd83e07ae9e777965c242d506c967d478c1a39557af2b18158d4f1ce17bba7f");
  ck("genuine_baseline_control",br.schema===1&&br.status==="PASS_FOURTEEN_THIRD_COLUMN50_SOURCE_CONTROL_REVIEW_INACTIVE"&&br.candidate.commit==="b61b5d294e89f4be7a0b04e2437ae61dfa48ec51"&&pin("original50/INDEPENDENT_CONTROL_REVIEW.json").sha256==="b0aa60bdf6ad6481beda6cc65601111299cf3a180efa9486638410e6107362f8");
  ck("genuine_baseline_complete_approval",eq(br.approved_immutable_input_sha256,Object.fromEntries(Object.entries(bp.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json")))&&eq(br.approved_scope,bp.new_scope)&&eq(br.approved_limits,bp.limits));
  const preservation=j("BASELINE50_PRESERVATION.json");
  ck("baseline_preservation_contract",preservation.baseline_commit==="1e29247b64bb17ecbb956800844514164753bdc3"&&preservation.baseline_packet_tree==="f120180957e0ddd5979ce4842c5198f30040f69a"&&preservation.files.length===2229&&preservation.all_original_bodies_unchanged===true);
  ck("baseline_graft_exact_paths",eq(Object.keys(rows).filter(p=>p.startsWith("original50/")).sort(),baseRows.map(r=>"original50/"+r.path).sort()));
  for(const r of baseRows){const path="original50/"+r.path,q=rows[path],p=preservation.files.find(x=>x.original_path===r.path);
   ck("baseline_row_"+r.path,!!q&&q.mode===r.mode&&q.bytes===r.bytes&&q.sha256===r.sha256&&q.git_blob_sha1===r.git_blob_sha1);
   ck("baseline_preserved_path_"+r.path,p?.current_path===path&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1);
   ck("baseline_old_pin_"+r.path,r.path==="gate_pins.json"?r.sha256===pin("original50/gate_pins.json").sha256:bp.files[r.path]===r.sha256);
  }
  ck("limits_unchanged",eq(pins.limits,bp.limits)&&eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  ck("runtime_unchanged",eq(pins.runtime,bp.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_entry_count===5145&&pins.runtime.inventory_regular_file_count===4672);
  const helperPins={"runtime_helpers.py":"9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429","restore_imports.py":"0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802","consumer_runtime_hydrate.py":"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867","runtime_manifest.json":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"};
  for(const[p,sha]of Object.entries(helperPins))ck("exact_helper_"+p,pin(p).sha256===sha&&files[p]===files["original50/"+p]);
  const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
  ck("actual_root_claim",eq(claim,meta.claim.task)&&claim.taskId==="p196-r64-fourteen-fourth-pruning-fifth-native-51-3-3"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===3&&pins.native_task_fence===3&&claim.status==="active"&&claim.resultEventId===null&&claim.expiresAt-claim.updatedAt===900000);
  ck("current_route",pins.proposed_branch==="research/f86-fourteen-fourth-pruning-fifth-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-fourteen-fourth-pruning-fifth-native-20261225.yml"&&pins.activation_blockers.length===2);
  const manifest=j("accepted_imports.json"),old=j("original50/accepted_imports.json"),component=j("THIRD_ACCEPTED_COMPONENT.json"),admission=j("ROOT_NATIVE_ACCEPTANCE.json"),row=component.row,run=j("selected_custody/selected_originals/r64-fourteen-third-column-native/evidence/run.json");
  ck("old50_exact_records",manifest.imports.length===51&&old.imports.length===50&&eq(manifest.imports.slice(0,50),old.imports));
  ck("old_provider_dictionary",eq(manifest.providers,old.providers)&&eq(manifest.records,old.records));
  const changed=["purpose","accepted_roots","imports","authority","third_column_extension_authority"];
  ck("all_other_manifest_fields",eq(Object.fromEntries(Object.entries(manifest).filter(([k])=>!changed.includes(k))),Object.fromEntries(Object.entries(old).filter(([k])=>!changed.includes(k)))));
  ck("manifest_exact_append",eq(manifest.imports[50],row)&&eq(manifest.authority,{...old.authority,historical50_authority_unchanged:true,current_extension:"third_column_extension_authority"})&&eq(manifest.third_column_extension_authority,component.authority));
  ck("current51_root_admission",pin("ROOT_NATIVE_ACCEPTANCE.json").bytes===22137&&pin("ROOT_NATIVE_ACCEPTANCE.json").sha256==="0f88c45f5b780062bbf9b389d4494a45d088ead7b0811030ec3cd84e5e187380"&&admission.schema===1&&admission.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&admission.accepted_inputs_before===50&&admission.branch_closure_count_after===51&&admission.accepted_modules===1&&admission.accepted_endpoints===1);
  ck("actual_admission_context",admission.original_run.head==="1e29247b64bb17ecbb956800844514164753bdc3"&&admission.original_run.run===51999213758&&admission.original_run.job===160775213218&&admission.original_run.attempt===1&&admission.original_run.status==="success"&&admission.original_run.log_attempts===1&&admission.original_run.artifact_attempts===0);
  ck("actual_selected_only_custody",admission.original_selected_custody.commit==="12da51bfd3a2ae595c46524fd09081efaa304511"&&admission.original_selected_custody.selected_members===9&&admission.original_selected_custody.full_archive_custody===false);
  ck("same_full_admission_component",eq(component.root_acceptance,admission)&&component.root_acceptance_commit==="d2bba2f512ddcb61104cb56683a7eb53519301fb"&&component.status==="GENUINE_ACCEPTED_THIRD_ORIGINAL_REUSE_ONLY");
  ck("same_original_run",pin("selected_custody/selected_originals/r64-fourteen-third-column-native/evidence/run.json").sha256==="58ec554fad1cd676f8b4ad021230e41a373e97d40564b6502a64df341a6a1edb"&&run.status==="passed"&&run.source_commit===admission.original_run.head&&run.pins_sha256===pin("original50/gate_pins.json").sha256&&eq(run.scope,bp.new_scope));
  ck("no_old_proof_execution",run.old_source_compilations===0&&run.old_replays===0&&run.version_probes===0&&run.canonical_key_updates===0&&run.canonical_activation===false);
  ck("original_three_stages",run.stages.length===3&&run.targets.length===1&&run.native_processes_started===3&&run.native_launch_attempts===3&&eq(run.stages.map(s=>s.stage),["compile","official_replay","imported_audit"]));
  const admitted=admission.targets[0],object=admitted.object,axioms=["propext","Classical.choice","Quot.sound"];
  ck("current_admitted_row_name",row.module===admitted.module&&row.module==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn"&&eq(row.imports,admitted.source_imports));
  ck("current_exact_object",object.bytes===3217248&&object.sha256==="e7a2f6ee5dbea1cbe5eaf05d4c083528c747ccd60f1d6f723440c25afb8778ce"&&object.git_blob_sha1==="7bd33a17c2ec9757bdd9f00b24d4813ad14194c6"&&object.crc32==="c6b56cc2"&&object.original_zip_mode===420);
  ck("current_saved_binary_read",eq(meta.objectReadback.actual,{bytes:object.bytes,sha256:object.sha256,git_blob_sha1:object.git_blob_sha1,crc32:object.crc32})&&meta.objectReadback.whole_read===true&&meta.objectReadback.original_acquisitions===0&&meta.objectReadback.proof_execution===0);
  const selected=j("selected_custody/SELECTED_BODY_BINDINGS.json").files,custody=j("ORIGINAL_SELECTED_CUSTODY_BINDINGS.json");
  ck("twenty_selected_custody_bodies",custody.files.length===20&&H.treeFromFiles(meta.custodyRows).sha==="df1f216280a03bc651eef1dd01db404cf3dff360"&&custody.selected_only===true&&custody.full_archive===false);
  for(const r of meta.custodyRows){const path="selected_custody/"+r.path,q=rows[path];ck("custody_row_"+r.path,!!q&&q.bytes===r.bytes&&q.sha256===r.sha256&&q.git_blob_sha1===r.git_blob_sha1&&q.mode===r.mode);}
  for(const [role,rel]of [["source","lean/"+row.module.replaceAll(".","/")+".lean"],["audit","lean/Audits/"+row.module.split(".").at(-1)+".lean"],["object","objects/"+row.module.replaceAll(".","/")+".olean"]]){
   const p=selected["r64-fourteen-third-column-native/"+rel],provider={kind:"repository_file",repository:"taco-jpg/p196-algorithm",commit:"12da51bfd3a2ae595c46524fd09081efaa304511",path:"research/checkpoints/f86-fourteen-third-column-original-selected-custody-20261225/selected_originals/r64-fourteen-third-column-native/"+rel,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1,original_mode:420};
   ck("saved_provider_"+role,eq(role==="audit"?row.original_acceptance.audit:row[role],provider));
  }
  ck("original_unknowns_preserved",row.original_trace_sha256===null&&row.original_provider_replay_key===null&&row.original_canonical_replay_key===null&&row.original_compiler_binary_sha256===null&&row.original_full_std_inventory===null&&row.new_ledger_membership===false&&row.current_reuse_only===true);
  ck("exact_original_authority_fields",eq(row.original_acceptance.original_run,admission.original_run)&&eq(row.original_acceptance.original_selected_custody,admission.original_selected_custody)&&eq(row.original_acceptance.stages,run.stages)&&eq(row.original_acceptance.original_target,run.targets[0])&&eq(row.original_acceptance.qualifications,admission.qualifications));
  for(let i=0;i<3;i++){const s=run.stages[i],pc=s.postcheck,path="selected_custody/selected_originals/r64-fourteen-third-column-native/evidence/"+s.log;
   ck("original_stage_"+i,s.status==="passed"&&s.returncode===0&&s.module===row.module&&Object.keys(admission.exact_native_commands[i]).every(k=>eq(s[k],admission.exact_native_commands[i][k])));
   ck("original_log_"+i,pin(path).sha256===s.log_sha256&&(s.stage==="official_replay"?files[path]==="":eq((files[path].match(/depends on axioms:\s*\[([\s\S]*?)\]/)||[])[1]?.split(",").map(x=>x.trim()),axioms)&&!files[path].includes("sorryAx")));
   ck("original50_postcheck_"+i,pc.status==="passed"&&pc.accepted_import_count===50&&pc.actual_link_count===50&&eq(pc.restored_objects,{status:"passed",count:50})&&pc.failures.length===0&&pc.mode_failures.length===0);
   ck("original_runtime5151_"+i,pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&pc.runtime.actual_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&pc.runtime.missing.length===0&&pc.runtime.extra.length===0&&pc.runtime.changed.length===0);
   ck("original_same_object_"+i,eq(pc.new_object_hashes,{[row.module.replaceAll(".","/")+".olean"]:object.sha256}));
  }
  const closure=j("EXACT_SOURCE_CLOSURE.json"),graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),targets=pins.targets,targetGraph=Object.fromEntries(targets.map(t=>[t.module,t.source_imports])),all={...graph,...targetGraph};
  ck("51_restored_graph",Object.keys(graph).length===51&&eq(graph,run.source_graph)&&eq(graph,{...Object.fromEntries(old.imports.map(r=>[r.module,r.imports])),[row.module]:row.imports}));
  ck("54_total_graph",targets.length===3&&Object.keys(all).length===54&&eq(closure.accepted_graph,graph)&&eq(closure.target_graph,targetGraph)&&eq(closure.graph,all));
  ck("90_project_5_std_edges",Object.values(all).flat().filter(n=>n.startsWith("P196.")).length===90&&Object.values(all).flat().filter(n=>n==="Std").length===5&&closure.project_edges===90&&closure.standard_edges===5);
  ck("current_exact_native_closure",eq([closure.accepted_inputs,closure.pending_inputs,closure.pending_admission_inputs,closure.new_modules,closure.endpoints,closure.native_stages],[51,0,0,3,3,9]));
  let available=new Set(Object.keys(graph));for(const t of targets){ck("ordered_target_imports_"+t.label,!available.has(t.module)&&t.source_imports.every(d=>available.has(d)));available.add(t.module);}
  const reached=new Set(),visiting=new Set();let dag=true;const visit=n=>{if(n==="Std")return;if(!all[n]||visiting.has(n)){dag=false;return;}if(reached.has(n))return;visiting.add(n);for(const d of all[n])visit(d);visiting.delete(n);reached.add(n);};visit(targets[2].module);
  ck("exact_reachable_DAG",dag&&reached.size===54&&Object.keys(all).every(n=>reached.has(n)));
  const sourceBindings=j("SOURCE_CURRENT_BINDINGS.json"),endpoints=j("ENDPOINTS.json").endpoints,freeze=j("source_current/EXACT_SOURCE_CLOSURE.json");
  ck("full59_source_body_map",sourceBindings.files.length===59&&sourceBindings.complete_fifth_candidate_files===57&&sourceBindings.genuine_fifth_review_selected_files===2&&sourceBindings.candidate_commit==="50716550426330ad6ba890cdf3160c104632f531"&&sourceBindings.fifth_review_commit==="84faa131db999f5033f6bf4b3d50eb908213077a");
  ck("full_source_graft",eq(Object.keys(rows).filter(p=>p.startsWith("source_current/")).sort(),sourceBindings.files.map(r=>r.current_path).sort()));
  for(const r of sourceBindings.files){const p="source_current/"+r.path,q=rows[p];ck("source_body_binding_"+r.path,r.current_path===p&&q?.mode===r.mode&&q?.bytes===r.bytes&&q?.sha256===r.sha256&&q?.git_blob_sha1===r.git_blob_sha1);}
  ck("three_current_genuine_source_reviews",eq(Object.values(pins.source_authorities).map(x=>x.review_commit),["dd0ee8a5f0887e848955cedbdd7a969816df2a1f","956e92af31cd297cfb0ce98cd2ec0026141a02a0","84faa131db999f5033f6bf4b3d50eb908213077a"]));
  ck("source_graph_unchanged",eq(freeze.graph,closure.graph)&&eq(freeze.accepted_graph,graph)&&eq({...freeze.pending_graph,...freeze.target_graph},targetGraph)&&freeze.native_acceptance===null&&freeze.pending_inputs===2);
  ck("historical_source_only_labels",j("source_current/pending/Pruning/PENDING_DEPENDENCIES.json")!==null&&j("DEPENDENCY_ADMISSION_RESOLUTION.json").historical_source_freeze_labels_unchanged===true);
  ck("explicit_current_admission_resolution",j("DEPENDENCY_ADMISSION_RESOLUTION.json").status==="EXPLICIT_THIRD_NATIVE_ADMISSION_FOURTH_PRUNING_FIFTH_SOURCE_ONLY"&&eq(j("DEPENDENCY_ADMISSION_RESOLUTION.json").current_accepted_row,row)&&eq(j("DEPENDENCY_ADMISSION_RESOLUTION.json").historical_fifth_source_closure,freeze)&&j("DEPENDENCY_ADMISSION_RESOLUTION.json").native_acceptance_of_new_targets===null);
  const oldEndpoint=j("original50/ENDPOINTS.json").endpoints[0],telescope=oldEndpoint.public_telescope;
  ck("all_full_endpoints",endpoints.length===3&&targets.every((t,i)=>t.module===endpoints[i].module&&t.endpoints.length===1&&t.endpoints[0]===endpoints[i].endpoint));
  const contractPaths=["source_current/prior_fourth/CURRENT_ENDPOINT_CONTRACT.json","source_current/pending/Pruning/CURRENT_ENDPOINT_CONTRACT.json","source_current/CURRENT_ENDPOINT_CONTRACT.json"];
  for(let i=0;i<3;i++){
   const t=targets[i],e=endpoints[i],a=pins.source_authorities[t.module],review=j(a.file),contract=j(contractPaths[i]),source=files[t.source_file],audit=files[t.audit_file],short=t.endpoints[0].split(".").at(-1),marker="theorem "+short;
   const actualType=source.split(marker)[1]?.split(" := by")[0],actualAuditType=audit.split("\nexample")[1]?.split(" :=")[0],imports=s=>[...s.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]);
   ck("target_source_pin_"+i,pin(t.source_file).bytes===t.source_bytes&&pin(t.source_file).sha256===t.source_sha256&&eq(imports(source),t.source_imports));
   ck("target_audit_pin_"+i,pin(t.audit_file).bytes===t.audit_bytes&&pin(t.audit_file).sha256===t.audit_sha256&&eq(imports(audit),[t.module])&&eq(t.audit_imports,[t.module]));
   ck("genuine_review_pin_"+i,pin(a.file).bytes===a.bytes&&pin(a.file).sha256===a.sha256&&pin(a.file).git_blob_sha1===a.git_blob_sha1&&pin(a.bindings_file).bytes===a.bindings_bytes&&pin(a.bindings_file).sha256===a.bindings_sha256&&pin(a.bindings_file).git_blob_sha1===a.bindings_git_blob_sha1);
   ck("genuine_review_schema_"+i,review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit===a.candidate_commit&&review.module===t.module&&review.endpoint===t.endpoints[0]&&eq(review.exact_source_scope,{new_modules:1,endpoints:1})&&review.native_acceptance===null);
   ck("genuine_review_source_audit_"+i,review.source.bytes===t.source_bytes&&review.source.sha256===t.source_sha256&&review.audit.bytes===t.audit_bytes&&review.audit.sha256===t.audit_sha256);
   ck("full_declared_source_type_"+i,source.split(marker).length===2&&actualType===e.literal_type&&review.complete_source_type===actualType&&e.full_declaration===marker+actualType&&H.pins(actualType).sha256===e.literal_type_sha256);
   ck("full_literal_audit_type_"+i,audit.split("\nexample\n").length===2&&actualAuditType===e.audit_literal_type&&review.complete_literal_audit_type===actualAuditType&&H.pins(actualAuditType).sha256===e.audit_literal_type_sha256);
   ck("original17_14_five_"+i,e.public_telescope===telescope&&review.public_telescope===telescope&&actualType.startsWith(telescope)&&actualAuditType.startsWith(telescope)&&(telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14&&eq([e.original_binders,e.original_premises,e.conclusion_implications,review.original_binders,review.original_premises,review.conclusion_implications],[17,14,5,17,14,5]));
   ck("full_frozen_contract_retained_"+i,eq(e,{...contract,literal_support:oldEndpoint.literal_support,tuple_coordinates:oldEndpoint.tuple_coordinates})&&contract.additional_public_premises===0&&contract.native_acceptance===null);
   ck("retained_Twelve_support_"+i,eq(e.literal_support,oldEndpoint.literal_support)&&e.literal_support.length===12);
   ck("exact_print_axioms_"+i,eq([...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[short])&&eq([...audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),t.endpoints));
   ck("exact_current_descriptor_"+i,eq(Object.keys(a.exact_source_scope).sort(),["endpoints","new_modules"])&&a.complete_source_type_field==="complete_source_type"&&a.complete_literal_audit_type_field==="complete_literal_audit_type");
  }
  const controller=files["run_gate.py"],workflow=files["WORKFLOW.yml"];
  for(const [kind,current,prior,file,count]of [["controller","run_gate.py","original50/run_gate.py","CONTROLLER_DELTA.json",8],["workflow","WORKFLOW.yml","original50/WORKFLOW.yml","WORKFLOW_DELTA.json",8]]){
   const delta=j(file);let forward=files[prior],back=files[current];ck(kind+"_group_count",delta.groups.length===count);
   for(let i=0;i<delta.groups.length;i++){const g=delta.groups[i];ck(kind+"_forward_occurrence_"+i,forward.split(g.before).length-1===g.occurrences);forward=forward.split(g.before).join(g.after);}
   ck(kind+"_whole_forward",forward===files[current]);
   for(let i=delta.groups.length-1;i>=0;i--){const g=delta.groups[i];ck(kind+"_inverse_occurrence_"+i,back.split(g.after).length-1===g.occurrences);back=back.split(g.after).join(g.before);}
   ck(kind+"_whole_inverse",back===files[prior]);ck(kind+"_before_after_pins",eq(delta.before,pin(prior))&&eq(delta.after,pin(current)));
  }
  const configDelta=j("CONFIG_DELTA.json"),copy=JSON.parse(JSON.stringify(pins));delete copy.files;
  ck("config16_group_count",configDelta.groups.length===16);
  for(const g of configDelta.groups.slice().reverse()){ck("config_current_"+g.key,eq(copy[g.key],g.had_after?g.after:undefined));if(g.had_before)copy[g.key]=g.before;else delete copy[g.key];}
  const oldNonFiles={...bp};delete oldNonFiles.files;ck("whole_nonfile_config_inverse",eq(copy,oldNonFiles));
  const begin="        def stage(",end='        need(len(record["targets"])',native=s=>s.slice(s.indexOf(begin),s.indexOf(end)),unit=native(controller);
  ck("exact_native3921",H.pins(unit).bytes===3921&&H.pins(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"&&unit===native(files["original50/run_gate.py"]));
  ck("single_native_process_site",(controller.match(/subprocess\.Popen\(/g)||[]).length===1&&!controller.includes("subprocess.run(")&&!controller.includes("native_decide"));
  ck("strict_fence_guards",controller.includes('claim["fence"] == 3')&&controller.includes('pins["native_task_fence"] == 3')&&controller.includes('claim["expiresAt"]-claim["updatedAt"] == 900000'));
  ck("three_nine_success_guard",controller.includes('len(record["targets"]) == 3 and len(record["stages"]) == 9')&&controller.includes('record["native_processes_started"] == 9 and record["native_launch_attempts"] == 9')&&controller.includes('len(objects) == 3 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 3'));
  ck("stop_first_failure_and_same_object",unit.includes('if row["returncode"] != 0:\n                raise RuntimeError("Actual stage failure: " + label)')&&unit.includes('need(digest(obj) == same_hash, "Same-object replay identity changed")')&&unit.includes('need(digest(obj) == same_hash, "Same-object imported audit identity changed")'));
  ck("sequential_object_availability",controller.includes('available = set(modules)')&&controller.includes('set(target["source_imports"]).issubset(available)')&&controller.includes('available.add(target["module"])'));
  ck("restore51_only",controller.includes('len(intake["modules"]) == 51')&&controller.includes('accepted_third_column_count=1')&&controller.includes('snapshot = restore.restore_accepted_imports('));
  ck("live_modes_and_runtime_postchecks",controller.includes('record["failure_import_modes"]')&&controller.includes('record["failure_runtime_postcheck"]')&&controller.includes('result["runtime"] = helper.verify_runtime_inventory')&&controller.includes('result["mode_failures"]')&&controller.includes('record["runtime_inventory_before_native"]'));
  ck("complete_inactive_review_binding",controller.includes('review.get("approved_immutable_input_sha256") == immutable')&&controller.includes('review.get("approved_code_sha256") == {n:files[n] for n in CODE}')&&controller.includes('review.get("approved_input_handoff_sha256") == files["ACCEPTED51_HANDOFF.json"]'));
  ck("strict_current_source_schema_guards",controller.includes('source_review["complete_source_type"] == source_type')&&controller.includes('source_review["complete_literal_audit_type"] == audit_type')&&controller.includes('source_review["candidate"]["commit"] == authority["candidate_commit"]')&&controller.includes('source_review["native_acceptance"] is None'));
  const projectionStart=workflow.indexOf("          text_targets={"),projectionEnd=workflow.indexOf("          try:\n",projectionStart);
  const projectionText=workflow.slice(projectionStart,projectionEnd).trim().slice("text_targets=".length).replace(/,\s*}/g,"}").replace(/\bNone\b/g,"null"),projection=JSON.parse(projectionText);
  const prefix="r64-fourteen-fourth-pruning-fifth-native/",expectedProjection={"r64-fourteen-fourth-pruning-fifth-bootstrap.log":null};
  for(const t of targets){const p=t.module.replaceAll(".","/"),label=t.module.split(".").at(-1);expectedProjection[prefix+"objects/"+p+".olean"]=null;expectedProjection[prefix+"lean/"+p+".lean"]={bytes:t.source_bytes,sha256:t.source_sha256};expectedProjection[prefix+"lean/Audits/"+label+".lean"]={bytes:t.audit_bytes,sha256:t.audit_sha256};for(const s of ["compile","official_replay","imported_audit"])expectedProjection[prefix+"evidence/"+label+"."+s+".log"]=null;}
  expectedProjection[prefix+"evidence/run.json"]=null;expectedProjection["r64-fourteen-fourth-pruning-fifth-native-export-manifest.json"]=null;
  ck("all21_exact_projection_paths",Object.keys(projection).length===21&&eq(projection,expectedProjection));
  const allowedLine=workflow.split("\n").find(l=>l.trim().startsWith("allowed_objects=")),allowed=JSON.parse("["+allowedLine.trim().slice("allowed_objects={".length,-1)+"]");
  ck("only_three_new_objects_exported",eq(allowed.sort(),targets.map(t=>prefix+"objects/"+t.module.replaceAll(".","/")+".olean").sort()));
  ck("workflow_route_and_schema",workflow.includes("branches: [research/f86-fourteen-fourth-pruning-fifth-native-20261225]")&&workflow.includes("pins.get('schema')!='p196-r64-fourteen-fourth-pruning-fifth-native-v1'")&&workflow.includes(pins.proposed_workflow));
  ck("workflow_current_code_AST_list",workflow.includes("'run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original50/run_gate.py'"));
  ck("workflow_check_before_runtime",workflow.indexOf(' --check\n')>=0&&workflow.indexOf(' --check\n')<workflow.indexOf("- name: Restore the exact previously exported runtime"));
  ck("workflow_quoted_stage_title",workflow.includes('- name: "Verify Fourth then Pruning then Fifth: three new modules and three complete endpoints"'));
  const names=[...workflow.matchAll(/^\s+- name: (.*)$/gm)].map(m=>m[1]);ck("workflow_colon_titles_quoted",names.every(n=>!n.includes(": ")||(n.startsWith('"')&&n.endsWith('"'))||(n.startsWith("'")&&n.endsWith("'"))));
  ck("workflow_resource_and_preservation_bounds",workflow.includes("timeout-minutes: 150")&&workflow.includes("if: always()")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("16*1024*1024")&&workflow.includes("original_provider_acquisition_requests':0"));
  const out=j("OUTPUT_AND_PRESERVATION_POLICY.json");
  ck("projection_policy_exact",eq(out.post_seal_projection_paths,Object.keys(expectedProjection))&&eq(out.exact_new_object_paths,allowed)&&out.per_file_projection_bytes===16777216&&out.total_projection_bytes===16777216);
  ck("actual_artifact_label",out.upload_artifact_label==="f86-fourteen-fourth-pruning-fifth-"+String.fromCharCode(36)+"{{ github.run_id }}-"+String.fromCharCode(36)+"{{ github.run_attempt }}"&&workflow.includes("name: "+out.upload_artifact_label));
  const allPins=Object.keys(pins.files).sort(),exported=new Set(Object.keys(rows).filter(p=>!p.endsWith(".olean"))),omissions=Object.keys(rows).filter(p=>p.endsWith(".olean")).sort(),model=j("PIN_EXPORT_DATA_MODEL.json");
  ck("exact_four_original_object_omissions",omissions.length===4&&eq(omissions,out.old_objects_omitted_only_from_future_export.map(r=>r.packet_path).sort())&&eq(omissions,model.omitted_paths));
  let present=0,absent=0,valid=true;const missing=[];
  for(const p of allPins){valid=valid&&pins.files[p]===rows[p].sha256;if(exported.has(p))present++;else{absent++;missing.push(p);const r=rows[p];valid=valid&&p.endsWith(".olean")&&out.old_objects_omitted_only_from_future_export.some(x=>x.packet_path===p&&x.sha256===r.sha256&&x.git_blob_sha1===r.git_blob_sha1&&x.bytes===r.bytes&&x.mode===r.mode);}}
  ck("executed_DATA_pin_export_loop",valid&&absent===4&&present===allPins.length-4&&model.all_pin_rows_checked===allPins.length&&model.present_pin_rows===present&&model.omitted_pin_rows===absent&&eq(model.naive_missing_lookups,missing)&&model.corrected_loop_passed===true);
  const expectedStages=targets.flatMap(t=>["compile","official_replay","imported_audit"].map(stage=>({module:t.module,stage})));
  ck("exact_nine_prospective_stages",expectedStages.length===9&&eq(j("READINESS.json").ordered_native_stages,expectedStages));
  for(let stop=0;stop<9;stop++){const launched=expectedStages.slice(0,stop+1),retained=new Set();for(let k=0;k<stop;k++)if(expectedStages[k].stage==="compile")retained.add(expectedStages[k].module);const complete=targets.filter((t,i)=>3*i+2<stop).map(t=>t.module);ck("translated_failure_prefix_"+stop,launched.length===stop+1&&complete.length===Math.floor(stop/3)&&complete.every(n=>retained.has(n))&&launched.every((s,i)=>s.module===targets[Math.floor(i/3)].module));}
  ck("new_targets_unaccepted",j("READINESS.json").status==="DISABLED_GENUINE_CURRENT_CONTROL_REVIEW_PENDING"&&j("READINESS.json").native_acceptance===null&&j("DEPENDENCY_ADMISSION_RESOLUTION.json").native_acceptance_of_new_targets===null);
  ck("handoff_and_closure_pins",pins.closure.expected_import_count===51&&pins.closure.file==="accepted_imports.json"&&pins.closure.sha256===pin("accepted_imports.json").sha256&&req.approved_handoff_file==="ACCEPTED51_HANDOFF.json");
  ck("publication_only_not_activation",j("PREPARATION_SCOPE.json").enabled===false&&j("PREPARATION_SCOPE.json").ref_updates===0&&j("PREPARATION_SCOPE.json").native_execution===0&&j("PREPARATION_SCOPE.json").original_acquisitions===0);
 } catch(error) { ck("unexpected_DATA_exception:"+String(error),false); }
 return {schema:1,status:failed.length?"FAIL_AUTHOR_DATA_CHECKS":"PASS_AUTHOR_DATA_CHECKS_UNEXECUTED_GATE",check_count:records.length,failed,records,
  source_and_control_execution:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,mathematical_model:0,original_provider:0,ref:0},
  qualification:"This is a DATA-only source/control author verification, not independent approval, source compilation, runtime restoration or native admission. Complete current text reads and authenticated inherited/binary reuse are separated in the frozen recipe and bindings."};
}
