function buildFourteen49Data(input) {
 const {config:c,claim,basefiles:b,baseRows,sourcefiles:s,sourceRows,custodyfiles:q,custodyBindings:qb,objectReadback:ob,acceptanceText}=input;
 const j=x=>JSON.stringify(x,null,2)+"\n", clone=x=>JSON.parse(JSON.stringify(x)), files={};
 const originalPins=JSON.parse(b["gate_pins.json"]), originalManifest=JSON.parse(b["accepted_imports.json"]);
 const admission=JSON.parse(acceptanceText), sr=JSON.parse(s["INDEPENDENT_SOURCE_REVIEW.json"]);
 const run=JSON.parse(q["selected_originals/r64-eight17-twelve-fourteen-native/evidence/run.json"]);
 const bp=pins(b["gate_pins.json"]);
 const preserved=baseRows.map(r=>({...r,sha256:r.path==="gate_pins.json"?bp.sha256:originalPins.files[r.path],
    original_path:r.path,current_path:"original48/"+r.path}));
 if(preserved.some(r=>!r.sha256))throw Error("Missing original baseline pin");
 if(treeFromFiles(baseRows).sha!=="c0c0d605429c50b70d093b73cffe4b26f7f9a7b3")throw Error("Actual baseline tree");
 files["ACTUAL_NATIVE_CLAIM.json"]=j({task:claim});
 files["ROOT_NATIVE_ACCEPTANCE.json"]=acceptanceText;
 files["BASELINE48_PRESERVATION.json"]=j({schema:1,baseline_commit:c.baseline,baseline_root:c.baseline_root,
   baseline_packet_tree:"c0c0d605429c50b70d093b73cffe4b26f7f9a7b3",files:preserved,
   qualification:"Exact original active48/2/2/6 bootstrap. Aggregate original FAILED after accepted Twelve prefix; this gate restores Twelve and compiles only repaired Fourteen."});
 files["BASELINE_CONTRACT.json"]=j({schema:1,baseline_commit:c.baseline,baseline_root:c.baseline_root,baseline_packet_tree:"c0c0d605429c50b70d093b73cffe4b26f7f9a7b3",
   baseline_file_count:baseRows.length,baseline_pins:bp,baseline_controller:pins(b["run_gate.py"]),baseline_workflow:pins(b["WORKFLOW.yml"]),
   genuine_control_review:{commit:"23313ea1882d7d982a2d6f7aed632a5962162805",file:"original48/INDEPENDENT_CONTROL_REVIEW.json",...pins(b["INDEPENDENT_CONTROL_REVIEW.json"])},
   baseline_is_not_current_approval:true,baseline_actual_failed_run:admission.original_run,all_baseline_bodies_preserved:true});
 const sourceMap=sourceRows.map(r=>({...r,sha256:pins(s[r.path]).sha256,current_path:"source_repair/"+r.path}));
 files["SOURCE_REPAIR_BINDINGS.json"]=j({schema:1,commit:"c840d53f89c33f012649545d4534907fc8390eb2",root:c.repair_root,packet_tree:"41f648dbefd11f9579932c0820cf3a0f2619a1cc",files:sourceMap,
   historical_source_metadata_unchanged:true,qualifications:sr.metadata_qualifications});
 const obRow={path:ob.path,bytes:ob.bytes,sha256:ob.sha256,git_blob_sha1:ob.git_blob_sha1,mode:"100644"};
 const custodyRows=[...Object.entries(qb).map(([path,r])=>({path,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode})),obRow].sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);
 const ct=treeFromFiles(custodyRows);
 files["ORIGINAL_SELECTED_CUSTODY_BINDINGS.json"]=j({schema:1,commit:c.custody_commit,root:c.custody_root,packet_tree:ct.sha,files:custodyRows.map(r=>({...r,current_path:"selected_custody/"+r.path})),
   complete_texts:22,complete_binary:1,full_archive_custody:false,original_artifact_requests:0,whole_raw_joblog_recopied:false,root_original_custody:admission.original_selected_custody});
 files["TWELVE_OBJECT_READBACK.json"]=j(ob);
 const a=admission.targets[0],name=a.module,ep=a.endpoints[0],prefix="r64-eight17-twelve-fourteen-native/";
 const proj=JSON.parse(q["ORIGINAL_PROJECTION_BINDINGS.json"]);
 const originalPaths={source:prefix+"lean/"+name.replaceAll(".","/")+".lean",object:prefix+"objects/"+name.replaceAll(".","/")+".olean",audit:prefix+"lean/Audits/"+name.split(".").at(-1)+".lean"};
 const provider=role=>{const z=proj[originalPaths[role]];return {kind:"repository_file",repository:c.repository,commit:c.custody_commit,path:c.custody_root+"/selected_originals/"+originalPaths[role],git_blob:z.git_blob_sha1,bytes:z.bytes,sha256:z.sha256,original_mode:z.original_zip_mode};};
 const row={module:name,imports:a.source_imports,source:provider("source"),object:provider("object"),
  original_acceptance:{commit:c.accepted_twelve_commit,path:c.accepted_twelve_root+"/ROOT_NATIVE_ACCEPTANCE.json",file:"ROOT_NATIVE_ACCEPTANCE.json",...pins(acceptanceText),
   status:admission.status,source_control_authorities:admission.source_control_authorities,original_run:admission.original_run,original_selected_custody:admission.original_selected_custody,
   original_target:run.targets[0],stages:run.stages.slice(0,3),excluded_target:admission.excluded_target,
   full_public_type:a.full_public_type,full_audit_type:a.full_audit_type,endpoints:a.endpoints,audit:provider("audit"),
   endpoint_axioms:a.endpoint_axioms,trace_sha256:null,canonical_replay_key:null,qualifications:admission.qualifications},
  original_source_mode:420,original_object_mode:420,original_trace_sha256:null,trace_provider:null,
  original_provider_replay_key:null,original_canonical_replay_key:null,original_compiler_binary_sha256:null,
  original_full_std_inventory:null,original_unknown_runtime_fields_preserved:true,new_ledger_membership:false,current_reuse_only:true,
  independently_admitted_original_same_object:true,
  mode_qualification:"Original source and object modes0644 are explicit selected-ZIP observations, hosted Git100644 is separate; unchanged resolver restores0444.",
  custody_qualification:"Root independently admitted only the actual three-stage Twelve prefix from complete original selected bytes. The later Fourteen compile failed. Whole archive was not acquired; no missing provenance is inferred."};
 const authority={root_acceptance_commit:c.accepted_twelve_commit,root_acceptance_file:"ROOT_NATIVE_ACCEPTANCE.json",root_acceptance_sha256:pins(acceptanceText).sha256,original_selected_custody_commit:c.custody_commit,
  accepted_module:name,accepted_object:provider("object"),original_failed_aggregate_preserved:true,old_native_processes:0};
 files["TWELVE_ACCEPTED_COMPONENT.json"]=j({schema:1,status:"GENUINE_ACCEPTED_TWELVE_PREFIX_ORIGINAL_REUSE_ONLY",root_acceptance:admission,root_acceptance_commit:c.accepted_twelve_commit,
   root_acceptance_file:"ROOT_NATIVE_ACCEPTANCE.json",row,authority});
 const manifest=clone(originalManifest);
 manifest.purpose="Restore49 exact admitted inputs, including the original Twelve successful prefix, for one repaired Fourteen consumer; no accepted proof execution.";
 manifest.accepted_roots=[name];manifest.imports.push(row);
 manifest.authority={...originalManifest.authority,historical48_authority_unchanged:true,current_extension:"twelve_extension_authority"};
 manifest.twelve_extension_authority=authority;files["accepted_imports.json"]=j(manifest);
 const oldTargets=originalPins.targets, target={...clone(oldTargets[1]),source_file:"source_repair/"+sr.source.file,source_sha256:sr.source.sha256,source_bytes:sr.source.bytes,
  audit_file:"source_repair/"+sr.audit.file,audit_sha256:sr.audit.sha256,audit_bytes:sr.audit.bytes,label:"FourteenRepaired"};
 const epFile=JSON.parse(s["ENDPOINTS.json"]),oldEp=clone(epFile.endpoints[0]);
 epFile.endpoints[0].source_sha256=target.source_sha256;files["ENDPOINTS.json"]=j(epFile);
 const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),tg={[target.module]:target.source_imports};
 const oldClosure=JSON.parse(b["EXACT_SOURCE_CLOSURE.json"]);
 const closure={...oldClosure,status:"EXACT_49_ACCEPTED_PLUS_ONE_REPAIRED_FOURTEEN_SOURCE_GRAPH",accepted_inputs:49,new_modules:1,endpoints:1,native_stages:3,
   accepted_graph:graph,target_graph:tg,graph:{...graph,...tg},admission_authority:authority};
 files["EXACT_SOURCE_CLOSURE.json"]=j(closure);
 const srcAuth={review_commit:"c840d53f89c33f012649545d4534907fc8390eb2",candidate_commit:c.repair_commit,file:"source_repair/INDEPENDENT_SOURCE_REVIEW.json",...pins(s["INDEPENDENT_SOURCE_REVIEW.json"]),
   bindings_file:"source_repair/INDEPENDENT_BINDINGS.json",bindings_bytes:pins(s["INDEPENDENT_BINDINGS.json"]).bytes,bindings_sha256:pins(s["INDEPENDENT_BINDINGS.json"]).sha256,
   exact_source_scope:sr.exact_source_scope,complete_source_type_field:"complete_source_type",complete_literal_audit_type_field:"complete_literal_audit_type",
   public_telescope_field:"public_telescope",original_binders_field:"original_binders",original_premises_field:"original_premises",conclusion_implications_field:"conclusion_implications",
   source_file:target.source_file,audit_file:target.audit_file};
 files["CURRENT_SOURCE_AUTHORITY.json"]=j({schema:1,module:target.module,authority:srcAuth});
 files["DEPENDENCY_ADMISSION_RESOLUTION.json"]=j({schema:1,status:"EXPLICIT_TWELVE_PREFIX_ADMISSION_FOURTEEN_REPAIR_STILL_UNCOMPILED",
  historical_source_freeze_labels_unchanged:true,historical_repair_provenance:JSON.parse(s["REPAIR_PROVENANCE.json"]),
  historical_source_review_qualifications:sr.metadata_qualifications,current_accepted_row:row,current_target_modules:[target.module],
  current_source_review:srcAuth,current_endpoint_hash_rebinding:{before:oldEp,after:epFile.endpoints[0],changed_fields:["source_sha256"],all_complete_types_unchanged:true},
  old_native_processes:0,native_acceptance_of_new_targets:null,current_scope:{accepted_inputs:49,new_modules:1,new_endpoints:1,native_stages:3}});
 files["ACCEPTED49_HANDOFF.json"]=j({schema:1,status:"GENUINE_ACCEPTED49_INPUT_BINDING",original48_manifest_sha256:pins(b["accepted_imports.json"]).sha256,
  accepted49_manifest_sha256:pins(files["accepted_imports.json"]).sha256,root_twelve_acceptance_commit:c.accepted_twelve_commit,original48_records_and_providers_unchanged:true,
  accepted_input_count:49,new_consumers_accepted:false,target_graph:tg,scope:{accepted_inputs:49,new_modules:1,new_endpoints:1,native_stages:3},
  original_failed_aggregate_remains_failed:true,current_original_log_or_artifact_requests:0});
 files["PREPARATION_SCOPE.json"]=j({schema:1,status:"INACTIVE_PREPARATION_DATA_SOURCE_ONLY",scope:{accepted_inputs:49,new_modules:1,new_endpoints:1,native_stages:3},task:claim,
  accepted_twelve_admission:c.accepted_twelve_commit,genuine_current_source_review:srcAuth.review_commit,root_sole_activation_and_original_intake:true,
  native_execution:0,controller_execution:0,helper_execution:0,model_execution:0,original_endpoint_requests:0,refs_updated:0,independent_control_review:"PENDING"});
 files["README.md"]="# Inactive repaired Fourteen consumer\n\nThis gate restores the exact48 previously admitted inputs and the independently admitted original Twelve object. It selects only the one-byte repaired Fourteen source and its unchanged complete original17/14/five audit. The prior aggregate native run remains failed; only Twelve's successful three-stage prefix is admitted.\n\nAll original bootstrap, source-review and selected-custody bytes are retained in exact immutable subtrees. Historical pending labels and the old endpoint source hash remain unchanged there. Current dependency and endpoint resolution is explicit. Root alone finalizes, activates and collects the next original. No old accepted theorem is compiled or replayed.\n";
 const graftRows=[...preserved.map(r=>({path:r.current_path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1})),
  ...sourceMap.map(r=>({path:r.current_path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1})),
  ...custodyRows.map(r=>({...r,path:"selected_custody/"+r.path}))];
 return {files,graftRows,targets:[target],sourceAuthority:srcAuth,component:JSON.parse(files["TWELVE_ACCEPTED_COMPONENT.json"]),custodyTree:ct.sha,closure};
}