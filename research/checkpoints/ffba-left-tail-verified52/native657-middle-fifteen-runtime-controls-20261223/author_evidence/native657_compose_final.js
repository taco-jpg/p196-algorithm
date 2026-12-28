function composeNative657Outer(input,H,J) {
 const P=input.provisional,oldRows=input.oldRows,providerFiles=input.providerFiles,pp=input.providerPeer,cp=input.controlPeer,wr=input.wrapperRepair;
 const reviewed={...P,...wr.corrected_files};
 const oldBy=new Map(oldRows.map(r=>[r.path,r])),files={...P},historyPrefix="author_evidence/native656_complete_predecessor/";
 const controlPrefix="research/checkpoints/ffba-left-tail-verified52/native657-middle-fifteen-runtime-controls-20261223";
 const providerPrefix="research/checkpoints/ffba-left-tail-verified52/original656-selected370-byte-provider-20261223";
 const workflowPath=".github/workflows/ffba-middle-fifteen-native657.yml";
 const clone=x=>JSON.parse(JSON.stringify(x));
 const identity=(path,text)=>({path,...H.id(text)});
 const assert=(ok,msg)=>{if(!ok)throw Error(msg);};
 assert(Object.keys(P).length===101,"Exact recovered101 boundary required");
 assert(oldRows.length===1412&&Object.keys(providerFiles).length===76,"Exact predecessor/provider counts required");
 const preservation=[];
 const remap=new Set(["target_plan.json","run_new_targets.py","restore_runtime36.py","workflow.template.yml.txt","AUTHOR_REPORT.json","MANIFEST.json","BINDING.json","provider_inputs/original656.json"]);
 for(const [path,text] of Object.entries(P)) {
  const destination=remap.has(path)?"history/native657_provisional/"+path:path;
  if(destination!==path){files[destination]=text;delete files[path];}
  preservation.push({original_path:path,retained_path:destination,...H.id(text)});
 }
 files["author_evidence/native657_PROVISIONAL_TO_FINAL.json"]=J({
  schema:"p196-native657-complete101-provisional-preservation/v1",
  original_index:input.provisionalIndex,original_whole:input.provisionalWhole,
  exact_files:101,rows:preservation,status:"ALL101_COMPLETE_TEXTS_RETAINED_WITH_EXACT_PATH_MAPPING"
 });
 files["provider_inputs/original656.json"]=wr.corrected_files["provider_inputs/original656.json"];
 for(const [p,t]of Object.entries(wr.corrected_files))files["history/native657_wrapper_successor/"+p]=t;
 files["author_evidence/native657_PROVIDER_WRAPPER_AUTHOR_MAP.json"]=input.wrapperRepairMapText;
 files["provider_authority/Copy370_INPUT_MANIFEST.json"]=providerFiles["INPUT_MANIFEST.json"];
 files["history/native657_composition_pre_wrapper_fix.js"]=input.preWrapperComposer;
 for(const [p,t] of Object.entries(pp.files))files[p]=t;
 for(const [p,t] of Object.entries(cp.files))files[p]=t;
 files["action_pins.json"]=input.actionPins;
 files["author_evidence/native657_compose_final.js"]=input.composerSource;
 const plan=clone(JSON.parse(reviewed["target_plan.json"]));
 assert(plan.targets.length===24&&plan.accepted_catalog_unchanged===707,"Fixed current24/707 plan required");
 const provider=plan.providers[0];
 assert(provider.id==="original656"&&provider.pairs===370,"Exact370 provider required");
 provider.author_packet.status="COMPLETE_AUTHOR_STATIC10505_FULL_READBACK_FULL_ENV6844_PEER_ADOPTED";
 provider.peer={
  status:"FULL_ENV6844_SOURCE_CONTRACT_PEER_ADOPTED_PROVIDER_NATIVE_PENDING",
  reviewer:"environment_recovery",source_correction_requested:false,
  subject_source:clone(pp.subject_source),
  report:clone(pp.report),binding:clone(pp.binding),transport:clone(pp.transport),
  full_readback:clone(pp.readback),cap_custody:clone(pp.custody),
  complete_functions:12,execution_findings:29,checks_adopted_not_rerun:6844,
  pre_reset10717_array:"LOST_UNSEALED_NOT_RECOUNTED"
 };
 plan.current_control_logic_review={
  status:"COMPLETE_INDEPENDENT_ENV_CURRENT24_CODE_SCOPE_PEER_ADOPTED_FINAL_BINDING_GATE_PENDING",
  reviewer:"environment_recovery",report:clone(cp.report),binding:clone(cp.binding),
  transport:clone(cp.transport),full_readback:clone(cp.readback),
  functions:29,literal_functions:22,changed_functions:7,strict_verifier_literal:true,
  source_peers_complete:true,provider_peer_pending:false,source_correction_requested:false,
  checks_adopted_not_rerun:cp.checks,
  final_native_approval:false,final_owner:"Root"
 };
 plan.status="INERT_FINAL_SOURCE_PROVIDER_AND_CURRENT_CONTROL_PEERS_COMPLETE_ROOT_FINAL_BINDING_CANDIDATE_GATE_PENDING";
 const planText=J(plan),planID=H.id(planText);
 files["target_plan.json"]=planText;
 for(const name of["run_new_targets.py","restore_runtime36.py"]){
  const before=reviewed[name],matches=before.match(/^PLAN_SHA = "[a-f0-9]{64}"$/gm)||[];
  assert(matches.length===1,name+" exact one PLAN_SHA required");
  files[name]=before.replace(matches[0],'PLAN_SHA = "'+planID.sha256+'"');
 }
 files["validate_static.py"]=P["validate_static.py"];
 const providerReceipt=provider.receipt_expected;
 files["runtime_provider_metadata.json"]=J({
  schema:"p196-native657-saved-runtime-provider-binding/v1",
  status:"INERT_COMPLETE_PROVIDER_CURRENT_CONTROL_PEERS_ADOPTED_ROOT_FINAL_GATE_PENDING",
  plan_identity:planID,provider_id:provider.id,provider_script:provider.source_identity,
  provider_peer_report:pp.report,provider_receipt_expected:providerReceipt,
  runtime_archive:provider.runtime_archive,runtime_transport:plan.runtime.transport,
  runtime_script:H.id(files["restore_runtime36.py"]),tool_executions:0,additional_downloads:0,
  transport_artifact_id_derivation:'provider["receipt_expected"]["artifact_id"] after exact validated provider receipt',
  inherited_root32_transport_review:"b6282689c2da60967e13c87a66f167f8f1af3d9f",
  runtime_provider_join:[
   "transport_artifact_id == receipt_expected.artifact_id",
   "transport_artifact_sha256 == receipt_expected.actual_zip_sha256",
   "provider_receipt_sha256 equals current provider receipt",
   "runtime_archive_path equals current provider runtime ZIP path"
  ]
 });
 files["README.md"]="# Native657 inert ordered24 continuation\n\n"+
  "Frozen base: Root176 68de8fb62c74579d21880de3c8ec83126dc1a29e. Current accepted authority is707. Accepted706 Q13 和707 EarlierPreimages are reused as immutable saved dependencies, without recompilation or checker replay.\n\n"+
  "The fixed cohort contains24 pending targets,273 proof bodies,155 fully qualified public audits 和691976 source bytes. B12SmallOrigin is first under Tail307; the observed phase42 repair is second under Env291. Six scoped preventive successors at positions4/5/6/16/18/23 are bound to complete Env504. The other16 sources 和 surviving order are literal.\n\n"+
  "Unchanged Copy370 supplies exactly370 required accepted pairs plus the existing runtime ZIP from one original656 artifact. All40 executable provider inputs are pinned separately from the complete76-file author history. Its full Env6844 peer is adopted; lost unsealed10717 detail rows are not recounted.\n\n"+
  "Every one of1412 previous control files is retained at its original path or as an exact immutable history mapping under author_evidence/native656_complete_predecessor/. The recovered101-file current boundary is also preserved in full. The pre-reset11268 author detail array was lost; its durable findings 和 separate1562 recovery checks remain explicit. Complete executable before/after bodies, inverses, source maps 和 metadata are retained.\n\n"+
  "A concrete preactivation wrapper mismatch is preserved: the provisional provider-input map used the internal keyed-object form, while the unchanged consumers require an array of file records and two Python AST filenames. The corrected control wrapper preserves exactly the same40 paths and byte identities; the provider author manifest remains literal. Its complete19-file correction packet and independent successor review are retained. No native failure is asserted.\n\n"+
  "The strict verifier, all real resource guards, dynamic runtime/provider artifact-ID/SHA joins, three CRC32 widths, single-download behavior 和 six workflow steps are unchanged. The final executable delta from the reviewed current boundary is only two PLAN_SHA substitutions; workflow binding supplies the one runtime-manifest SHA.\n\n"+
  "Root owns final independent binding adoption, actual candidate/tree/ref activation 和 once-only terminal original intake. Author preparation executes no provider, compiler, checker, installer, original endpoint or native workflow.\n";
 const oldManifest=JSON.parse(P["history/native656/controls_manifest.json"]),runtimeRows=new Map(oldManifest.files.map(r=>[r.path,clone(r)]));
 const excluded=p=>/^(author_evidence|preparation|validation)\//.test(p)||["MANIFEST.json","BINDING.json","AUTHOR_REPORT.json","controls_manifest.json","workflow.template.yml.txt"].includes(p);
 for(const[path,text]of Object.entries(files))if(!excluded(path))runtimeRows.set(path,identity(path,text));
 const runtimeManifest={
  schema:"p196-native657-exact-controls-runtime-manifest/v1",status:"INERT_EXACT_INPUTS_BOUND_NO_EXECUTION",
  files:[...runtimeRows.values()].sort((a,b)=>a.path.localeCompare(b.path)),
  python_asts:clone(oldManifest.python_asts),provider_input_manifests:["provider_inputs/original656.json"],
  upload_only_exclusions:clone(plan.upload_only_exclusions),
  compiler_calls:0,checker_calls:0,provider_calls:0,ref_actions:0
 };
 files["controls_manifest.json"]=J(runtimeManifest);
 const runtimeID=H.id(files["controls_manifest.json"]);
 const wf=P["workflow.template.yml.txt"];
 assert(wf.split("PENDING_NATIVE657_MANIFEST_SHA").length===2,"Exact workflow manifest placeholder required");
 files["workflow.template.yml.txt"]=wf.replace("PENDING_NATIVE657_MANIFEST_SHA",runtimeID.sha256);
 const finalDelta={
  schema:"p196-native657-reviewed-provisional-final-binding-delta/v1",
  plan_before:H.id(reviewed["target_plan.json"]),plan_after:planID,
  original_provisional_plan:H.id(P["target_plan.json"]),wrapper_correction:H.id(input.wrapperRepairMapText),
  permitted_plan_changes:["status","current_control_logic_review","providers[0].author_packet.status","providers[0].peer"],
  plan_complete_before:reviewed["target_plan.json"],plan_complete_after:planText,
  executables:["run_new_targets.py","restore_runtime36.py","validate_static.py","workflow.template.yml.txt"].map(path=>({
   path,before:H.id(reviewed[path]),after:H.id(files[path]),complete_before:reviewed[path],complete_after:files[path],
   delta_kind:path==="validate_static.py"?"LITERAL":path==="workflow.template.yml.txt"?"ONE_MANIFEST_SHA_SUBSTITUTION":"ONE_PLAN_SHA_SUBSTITUTION"
  })),
  all_targets_resources_and_provider_execution_fields_literal:true,final_native_approval:false
 };
 files["author_evidence/native657_FINAL_DELTA.json"]=J(finalDelta);
 function buildRows(currentFiles){
  const by=new Map(oldRows.map(r=>[r.path,clone(r)])),overwrites=[];
  for(const old of oldRows){
   const next=currentFiles[old.path];
   const overwrite=["MANIFEST.json","BINDING.json"].includes(old.path)||(typeof next==="string"&&H.id(next).git_blob!==old.git_blob);
   if(overwrite){
    const path=historyPrefix+old.path;
    assert(!by.has(path)||by.get(path).git_blob===old.git_blob,"History collision "+path);
    if(typeof currentFiles[path]==="string")assert(H.id(currentFiles[path]).git_blob===old.git_blob,"History text mismatch "+path);
    by.set(path,{...clone(old),path});
    overwrites.push({old_path:old.path,preserved_path:path,...clone(old)});
   }
  }
  for(const[path,text]of Object.entries(currentFiles))by.set(path,{path,...H.id(text),mode:"100644",type:"blob"});
  const rows=[...by.values()].sort((a,b)=>a.path.localeCompare(b.path));
  const inverse=oldRows.map(old=>{
   const preserved=overwrites.find(r=>r.old_path===old.path);
   const source_path=preserved?preserved.preserved_path:old.path,now=by.get(source_path);
   assert(now&&["bytes","sha256","git_blob","mode","type"].every(k=>now[k]===old[k]),"Predecessor inverse differs "+old.path);
   return{old_path:old.path,current_path:source_path,...clone(old)};
  });
  return{rows,overwrites,inverse};
 }
 const prior=buildRows(files);
 files["author_evidence/native656_WHOLE_PREDECESSOR_INVERSE.json"]=J({
  schema:"p196-native657-whole1412-predecessor-inverse/v1",
  original_tree:"4dda70ac16a0354d57684a2b76f3548e3fa8f518",original_files:1412,
  overwritten_files:prior.overwrites.length,rows:prior.inverse,
  all_old_bytes_sha_git_mode_type_preserved:true,history_full_text_or_actual_blob_locator:true
 });
 return{files,plan,plan_identity:planID,runtime_manifest:runtimeManifest,runtime_identity:runtimeID,
  workflow_identity:H.id(files["workflow.template.yml.txt"]),final_delta:finalDelta,
  provisional_preservation:preservation,buildRows,controlPrefix,providerPrefix,workflowPath,providerFiles};
}