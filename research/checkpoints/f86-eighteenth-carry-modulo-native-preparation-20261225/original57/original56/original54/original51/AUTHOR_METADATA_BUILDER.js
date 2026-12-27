function buildFPPMetadata(I,H) {
 const J=x=>JSON.stringify(x,null,2)+"\n",cp=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>H.canon(a)===H.canon(b),F={},R={};
 const put=(path,body)=>{F[path]=body;R[path]={path,mode:"100644",...H.pins(body)};};
 const graft=(prefix,rows,bodies)=>{for(const r of rows)R[prefix+r.path]={...r,path:prefix+r.path};for(const[p,s]of Object.entries(bodies))put(prefix+p,s);};
 graft("original50/",I.baseRows,I.basefiles);
 graft("source_current/",I.sourceRows,I.sourcefiles);
 graft("selected_custody/",I.custodyRows,I.custodyfiles);
 const oldPins=JSON.parse(I.basefiles["gate_pins.json"]),oldManifest=JSON.parse(I.basefiles["accepted_imports.json"]),oldClosure=JSON.parse(I.basefiles["EXACT_SOURCE_CLOSURE.json"]);
 const acceptance=JSON.parse(I.acceptance),admitted=acceptance.targets[0],name=admitted.module,endpoint=admitted.endpoints[0],prefix="selected_originals/r64-fourteen-third-column-native/";
 const run=JSON.parse(I.custodyfiles[prefix+"evidence/run.json"]),saved=JSON.parse(I.custodyfiles["SELECTED_BODY_BINDINGS.json"]).files,accPin=H.pins(I.acceptance);
 const provider=rel=>{const p=saved["r64-fourteen-third-column-native/"+rel];return {kind:"repository_file",repository:I.config.repository,commit:I.config.third_custody,path:I.config.third_custody_root+"/"+prefix+rel,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1,original_mode:p.original_zip_mode};};
 const sourceProvider=provider("lean/"+name.replaceAll(".","/")+".lean"),objectProvider=provider("objects/"+name.replaceAll(".","/")+".olean"),auditProvider=provider("lean/Audits/"+name.split(".").at(-1)+".lean");
 const row={module:name,imports:admitted.source_imports,source:sourceProvider,object:objectProvider,
 original_acceptance:{commit:I.config.third_acceptance,path:I.config.third_acceptance_root+"/ROOT_NATIVE_ACCEPTANCE.json",file:"ROOT_NATIVE_ACCEPTANCE.json",...accPin,status:acceptance.status,
 source_control_authorities:acceptance.source_control_authorities,original_run:acceptance.original_run,original_selected_custody:acceptance.original_selected_custody,
 original_target:run.targets[0],stages:run.stages,full_public_type:admitted.full_public_type,full_audit_type:admitted.full_audit_type,endpoints:admitted.endpoints,audit:auditProvider,
 endpoint_axioms:admitted.endpoint_axioms,trace_sha256:null,canonical_replay_key:null,qualifications:acceptance.qualifications},
 original_source_mode:420,original_object_mode:420,original_trace_sha256:null,trace_provider:null,original_provider_replay_key:null,original_canonical_replay_key:null,
 original_compiler_binary_sha256:null,original_full_std_inventory:null,original_unknown_runtime_fields_preserved:true,new_ledger_membership:false,current_reuse_only:true,
 independently_admitted_original_same_object:true,mode_qualification:"Original selected ZIP0644 and saved Git100644 are distinct; the unchanged resolver restores0444.",
 custody_qualification:"Genuine Root original ThirdColumn compile/replay/full audit is admitted from complete selected bytes. Full archive was not acquired. This consumer restores the admitted object without proof execution."};
 const authority={schema:1,status:"GENUINE_ACCEPTED_ORIGINAL_THIRD_COLUMN_EXTENSION",root_acceptance_commit:I.config.third_acceptance,root_acceptance_sha256:accPin.sha256,
 source_control_authorities:acceptance.source_control_authorities,original_run:acceptance.original_run,original_selected_custody:acceptance.original_selected_custody,
 original50_records_and_providers_unchanged:true,accepted_inputs_before:50,accepted_inputs_after:51,old_proof_execution:0,canonical_key_updates:0};
 const component={schema:1,status:"GENUINE_ACCEPTED_THIRD_ORIGINAL_REUSE_ONLY",root_acceptance_commit:I.config.third_acceptance,root_acceptance:acceptance,row,authority};
 const manifest={...cp(oldManifest),purpose:"Restore exactly51 genuinely accepted inputs, then compile FourthColumn, Q14Pruning and FifthColumn once in that order; no accepted proof execution.",
 accepted_roots:[name],imports:[...cp(oldManifest.imports),row],authority:{...cp(oldManifest.authority),historical50_authority_unchanged:true,current_extension:"third_column_extension_authority"},third_column_extension_authority:authority};
 put("ROOT_NATIVE_ACCEPTANCE.json",I.acceptance);put("THIRD_ACCEPTED_COMPONENT.json",J(component));put("accepted_imports.json",J(manifest));
 const targets=[],sourceAuthorities={},contracts={},retentionKeys={},endpoints=[],oldEndpoint=JSON.parse(I.basefiles["ENDPOINTS.json"]).endpoints[0];
 for(const q of I.sourceSpecs){
  const contract=JSON.parse(I.sourcefiles[q.contract]),module=contract.module,ep=contract.endpoint,review=JSON.parse(I.sourcefiles[q.review]),reviewPin=H.pins(I.sourcefiles[q.review]),bindingsPin=H.pins(I.sourcefiles[q.bindings]);
  const sourceText=I.sourcefiles[q.source],auditText=I.sourcefiles[q.audit],imports=s=>[...s.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]);
  const target={label:q.label,module,source_file:"source_current/"+q.source,source_sha256:contract.source_sha256,source_bytes:contract.source_bytes,
   audit_file:"source_current/"+q.audit,audit_sha256:contract.audit_sha256,audit_bytes:contract.audit_bytes,source_imports:imports(sourceText),audit_imports:imports(auditText),endpoints:[ep],audit_print_names:{[ep]:ep}};
  if(review.schema!==1||review.status!=="PASS_UNCOMPILED"||review.candidate.commit!==q.candidate||review.source.sha256!==target.source_sha256||review.audit.sha256!==target.audit_sha256||review.module!==module||review.endpoint!==ep||review.native_acceptance!==null)throw Error("Current genuine source authority "+q.label);
  if(!eq(review.exact_source_scope,{new_modules:1,endpoints:1})||review.complete_source_type!==contract.literal_type||review.complete_literal_audit_type!==contract.audit_literal_type||review.public_telescope!==contract.public_telescope)throw Error("Current source schema/type "+q.label);
  targets.push(target);contracts[module]="source_current/"+q.contract;
  retentionKeys[module]=q.label==="Fourth"?"retained_full_previous_conclusions":q.label==="Pruning"?"retained_entire_fourth_conclusion":"retained_entire_pruning_conclusion";
  if(contract[retentionKeys[module]]!==true)throw Error("Retained entire prior conclusion "+q.label);
  sourceAuthorities[module]={review_commit:q.review_commit,candidate_commit:q.candidate,file:"source_current/"+q.review,...reviewPin,
   bindings_file:"source_current/"+q.bindings,bindings_bytes:bindingsPin.bytes,bindings_sha256:bindingsPin.sha256,bindings_git_blob_sha1:bindingsPin.git_blob_sha1,
   exact_source_scope:review.exact_source_scope,complete_source_type_field:"complete_source_type",complete_literal_audit_type_field:"complete_literal_audit_type",public_telescope_field:"public_telescope",
   original_binders_field:"original_binders",original_premises_field:"original_premises",conclusion_implications_field:"conclusion_implications",source_file:target.source_file,audit_file:target.audit_file};
  endpoints.push({...cp(contract),literal_support:oldEndpoint.literal_support,tuple_coordinates:oldEndpoint.tuple_coordinates});
 }
 put("ENDPOINTS.json",J({schema:1,status:"THREE_CURRENT_GENUINE_SOURCE_REVIEWED_FULL_ENDPOINTS_UNCOMPILED",endpoints}));
 const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),targetGraph=Object.fromEntries(targets.map(t=>[t.module,t.source_imports])),allGraph={...graph,...targetGraph},sourceFreeze=JSON.parse(I.sourcefiles["EXACT_SOURCE_CLOSURE.json"]);
 if(!eq(allGraph,sourceFreeze.graph)||!eq(graph,oldClosure.graph)||!eq(graph,sourceFreeze.accepted_graph))throw Error("Exact54 graph/admission join");
 const closure={schema:1,status:"EXACT51_ACCEPTED_THREE_NEW_SOURCE_CLOSURE",accepted_inputs:51,pending_inputs:0,pending_admission_inputs:0,new_modules:3,endpoints:3,native_stages:9,
 total_nodes:54,project_edges:90,standard_edges:5,accepted_graph:graph,target_graph:targetGraph,graph:allGraph,topological_order:sourceFreeze.topological_order,
 source_history_unchanged:true,current_dependency_admission:I.config.third_acceptance,native_acceptance:null,new_object:null};
 put("EXACT_SOURCE_CLOSURE.json",J(closure));
 put("DEPENDENCY_ADMISSION_RESOLUTION.json",J({schema:1,status:"EXPLICIT_THIRD_NATIVE_ADMISSION_FOURTH_PRUNING_FIFTH_SOURCE_ONLY",historical_fifth_source_closure:sourceFreeze,
 current_accepted_row:row,current_source_authorities:sourceAuthorities,current_target_modules:targets.map(t=>t.module),
 current_native_admission:{commit:I.config.third_acceptance,...accPin},historical_source_freeze_labels_unchanged:true,native_acceptance_of_new_targets:null,accepted_proof_reexecution:0}));
 put("ACCEPTED51_HANDOFF.json",J({schema:1,status:"GENUINE_ACCEPTED51_INPUT_BINDING",original50_manifest_sha256:H.pins(I.basefiles["accepted_imports.json"]).sha256,
 accepted51_manifest_sha256:R["accepted_imports.json"].sha256,root_third_acceptance_commit:I.config.third_acceptance,
 original50_records_and_providers_unchanged:true,new_consumers_accepted:false,source_scope:I.config.scope,target_graph:targetGraph,old_proof_execution:0}));
 put("BASELINE50_PRESERVATION.json",J({schema:1,baseline_commit:I.config.baseline,baseline_root:I.config.baseline_root,baseline_packet_tree:I.config.baseline_packet,original_files:2229,
 all_original_bodies_unchanged:true,files:I.baseRows.map(r=>({...r,original_path:r.path,current_path:"original50/"+r.path}))}));
 put("SOURCE_CURRENT_BINDINGS.json",J({schema:1,candidate_commit:I.sourceSpecs[2].candidate,candidate_packet_tree:"f22597d9c9436e72374b59a3930ddd0f085f6013",
 candidate_root:"research/checkpoints/f86-fourteen-fifth-column-same-history-source-20261225",fifth_review_commit:I.sourceSpecs[2].review_commit,
 complete_fifth_candidate_files:57,genuine_fifth_review_selected_files:2,historical_source_metadata_unchanged:true,source_authorities:sourceAuthorities,
 files:I.sourceRows.map(r=>({...r,current_path:"source_current/"+r.path}))}));
 put("ORIGINAL_SELECTED_CUSTODY_BINDINGS.json",J({schema:1,commit:I.config.third_custody,root:I.config.third_custody_root,packet_tree:I.config.third_custody_packet,
 selected_only:true,full_archive:false,files:I.custodyRows.map(r=>({...r,current_path:"selected_custody/"+r.path})),object_readback:I.objectReadback,
 text_coverage:{fresh_complete_bodies:17,exact_prior_source_aliases:2},original_acquisitions:0,proof_execution:0}));
 put("ACTUAL_NATIVE_CLAIM.json",J(I.claim));
 for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])put(p,I.basefiles[p]);
 return {files:F,rows:R,oldPins,manifest,component,targets,sourceAuthorities,contracts,retentionKeys,closure,sourceFreeze,oldEndpoint,scope:I.config.scope};
}