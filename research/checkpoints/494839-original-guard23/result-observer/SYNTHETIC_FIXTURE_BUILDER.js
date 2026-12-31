function buildGuard23SyntheticFixture(planTemplate,H,options={}){
 const clone=v=>JSON.parse(JSON.stringify(v)),P=clone(planTemplate),{utf8,bytesPin,textPin,canonical,equal}=H;
 const M=new Map(),C=new Map(),readLog=[],sourceTargets=[];
 const put=(path,value)=>{const b=value instanceof Uint8Array?value:typeof value==="string"?utf8(value):utf8(JSON.stringify(value,null,2)+"\n");M.set(path,b);const p=bytesPin(b);C.set(path,p);return p;};
 const dig=v=>{const p=textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 const st=p=>({bytes:p.bytes,sha256:p.sha256});
 const audit=(names,axioms=[])=>names.map(n=>"'"+n+"' depends on axioms: ["+axioms.join(", ")+"]\n").join("");
 const makeBlob=(n,seed)=>Uint8Array.from({length:n},(_,i)=>(seed+i*17)%251);
 const origin={run_id:900023,job_id:900024,activation_commit:"a".repeat(40),stage_commit:"b".repeat(40),attempt:1,original_job_completed:true,root_custody_record:textPin("SYNTHETIC_ROOT_CUSTODY\n"),original_inventory:textPin("SYNTHETIC_COMPLETE_INVENTORY\n"),root_authenticated_original_custody:true,complete_output_inventory:true,original_run_reexecutions:0,original_endpoint_reacquisitions:0,original_decoded_log_acquired:true};
 const restored=[],ready=new Set();
 for(const p of P.providers){
  const r={module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:p.original_qualification_locator,original_qualification_digest:p.original_qualification_digest,original_qualification_scope_unchanged:true,retained_carrier:p.catalogue_row,new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0};
  if(!equal(dig(r),p.expected_restore_record_digest))throw Error("Synthetic restore projection differs from immutable plan "+p.module);
  put(p.restore_receipt_path,r);C.set(p.transport.retained_path,p.transport.payload);restored.push(r);ready.add(p.module);
 }
 const catalogue={...P.prior_catalogue_metadata,rows:P.providers.map(p=>p.catalogue_row)};
 P.prior_carrier_catalog=put("prior_object_carriers/CARRIER_CATALOG.json",catalogue);
 put("RESTORED_GUARD22_SUBSET.json",{schema:"P196_ORIGINAL_GUARD23_EXACT_SUBSET_COPY_RESULT_V1",descriptor:P.prior_descriptor,catalogue:P.prior_carrier_catalog,rows:restored,original_qualification_scope_unchanged:true,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0});
 const np=P.new_external_carriers,p=np.provider,donor=p.compile_artifact,root=np.evidence_root;
 const sourceText=("-- SYNTHETIC NORMALIZE SOURCE, NEVER COMPILED\n"+" ".repeat(5250)).slice(0,5250),object=makeBlob(488872,7),outer=makeBlob(donor.outer_archive.bytes,11),inner=makeBlob(donor.inner_archive.bytes,13);
 p.source=textPin(sourceText);p.object=bytesPin(object);donor.outer_archive=st(bytesPin(outer));donor.inner_archive=bytesPin(inner);
 const reports=clone(p.recorded_audit_reports),oldAuditText=p.exact_ordered_audit_names.map(x=>"#print axioms "+x+"\n").join("");
 np.original_audit_source=textPin(oldAuditText);np.original_audit_source_utf8=oldAuditText;
 const namedOut=reports.map(r=>"'"+r.name+"' depends on axioms: ["+r.axioms.join(", ")+"]\n").join("");
 const stageTexts={compile:{stdout:namedOut,stderr:""},official_checker:{stdout:"replaying "+p.module+"\n",stderr:""},imported_axiom_audit:{stdout:namedOut,stderr:""}};
 const stages={};
 for(const [n,t]of Object.entries(stageTexts)){
  stages[n]={label:"synthetic-"+n,status:"COLLECTED",process_created:true,pid:700,exit_code:0,wall_timeout:false,elapsed_seconds:0.1,stdout_identity:textPin(t.stdout),stderr_identity:textPin(t.stderr)};
  np.stage_streams[n]={stdout:stages[n].stdout_identity,stderr:stages[n].stderr_identity};
  put(root+"/original_streams/"+n+".stdout.txt",t.stdout);put(root+"/original_streams/"+n+".stderr.txt",t.stderr);
 }
 const original={schema:"FFBA_ROOT361_ORIGINAL_TARGET_V1",status:"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",verification_status:"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",module:p.module,source:p.source,source_after:p.source,object:p.object,imports:p.imports,verification_scope:"PUBLIC_THEOREM_AUDITS",expected_public_theorem_audits:6,expected_imported_axiom_reports:6,expected_existing_api_type_checks:[],imported_api_type_checks:{names:[],passed:true,source:np.original_audit_source},runtime_integrity_before:p.original_runtime,runtime_integrity_after:p.original_runtime,invocations:1,source_commit:p.original_head,input_manifest:p.original_manifest,inline_axiom_audit:{passed:true,reports,expected:p.exact_ordered_audit_names},imported_axiom_audit:{passed:true,reports,expected:p.exact_ordered_audit_names},stages};
 np.original_receipt=put(root+"/ORIGINAL_RECEIPT.json",original);np.original_receipt_digest=dig(original);
 const form={schema:"SYNTHETIC_FORMAT_ONLY",original_receipt:np.original_receipt,derived_member_paths:np.expected_compile_metadata_paths,compile_metadata_status:"COMPILE_COLLECTED_AWAITING_CHECKS"};
 np.format_derivation=put(root+"/ORIGINAL_FORMAT_DERIVATION.json",form);np.format_derivation_digest=dig(form);
 np.descriptor_document.provider=p;np.descriptor_document.original_receipt=np.original_receipt;np.descriptor_document.format_derivation=np.format_derivation;np.descriptor_document.stage_streams=np.stage_streams;
 np.descriptor=put(root+"/DESCRIPTOR.json",np.descriptor_document);
 put(root+"/ORIGINAL_IMPORTED_AUDIT.lean.txt",oldAuditText);
 const captured=clone(original);captured.status="COMPILE_COLLECTED_AWAITING_CHECKS";captured.stages={compile:{...stages.compile,...stageTexts.compile}};captured.exact_source_utf8=sourceText;
 put(root+"/original_members/"+p.source_member,sourceText);put(root+"/original_members/"+p.object_member,object);
 put(root+"/original_members/"+p.compile_receipt_member,captured);put(root+"/original_members/"+p.compile_stdout_member,namedOut);put(root+"/original_members/"+p.compile_stderr_member,"");
 put(root+"/owned-original-pass/"+p.source.git_blob+"-compile-receipt.json",captured);
 const sp="sources/"+p.module.replaceAll(".","/")+".lean",op="objects/"+p.module.replaceAll(".","/")+".olean";
 put(root+"/"+sp,sourceText);put(root+"/"+op,object);
 const outerName="donor-"+donor.donor_id+".zip",innerName=donor.donor_id+".tar.gz";
 const outerPin=put(root+"/"+outerName,outer),innerPin=put(root+"/"+innerName,inner);
 put(root+"/donors/"+donor.donor_id+".json",{id:donor.artifact_id,expired:false,size_in_bytes:donor.outer_archive.bytes,digest:"sha256:"+donor.outer_archive.sha256,name:donor.artifact_name,workflow_run:{id:donor.run,head_sha:donor.head}});
 const copyCounts={new_external_archive_acquisition_attempts:1,artifact_metadata_requests:1,artifact_redirect_requests:1,bounded_public_download_attempts:1,new_external_archive_acquisitions:1,providers_installed:1,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,official_checker_invocations:0,existing_guard_1_through_22_endpoint_rereads:0,new_full_public_type_credit:0};
 put(root+"/REQUEST_COUNTS.json",{schema:"P196_GUARD23_RUN_NORMALIZE_REQUESTS_V1",counts:copyCounts,started_artifact_ids:[donor.artifact_id],metadata_artifact_ids:[donor.artifact_id]});
 const cr={module:p.module,source:p.source,object:p.object,imports:p.imports,kind:"ROOT361_ORIGINAL_NAMED_AUDITS",status:"RESTORED_EXACT_ORIGINAL_THREE_STAGE_PASS",original_receipt:np.original_receipt,original_verification_scope:p.verification_scope,original_ordered_audits:p.recorded_audit_reports,original_runtime:p.original_runtime,retained_source_path:sp,retained_object_path:op,exact_original_outer_archive:{path:outerName,pin:outerPin},exact_original_inner_archive:{path:innerName,pin:innerPin},new_external_archive_acquisitions:1,new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,official_checker_invocations:0,existing_guard_1_through_22_endpoint_rereads:0,historical_registry_or_ledger_writes:0};
 const copyResult={schema:"P196_GUARD23_RUN_NORMALIZE_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",copies:[cr],counts:copyCounts,source_and_object_bytes_unchanged:true,new_object_and_archives_full_cloud_bytes:true};
 const copyResultPin=put(root+"/COPY_ONLY_RUN_NORMALIZE_RESULT.json",copyResult);ready.add(p.module);
 const expected=P.providers.map(p=>({path:p.transport.retained_path,pin:p.transport.payload})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const inventory={schema:P.omission_inventory_schema,task:P.task,run_id:origin.run_id,head:origin.activation_commit,scope:"PRIOR37_PROVIDER_PAYLOADS_ONLY",catalogue:{path:"prior_object_carriers/CARRIER_CATALOG.json",pin:P.prior_carrier_catalog},configured:true,complete:true,expected,retained_and_omitted:expected,missing:[],expected_count:37,omitted_count:37,omitted_payload_bytes:19888945,artifact_retention:true,new_source_type_object_payloads_omitted:0,new_normalize_object_or_archive_payloads_omitted:0,source_or_provider_or_type_execution:0,first_carrier_import:{configured:true,complete:true,expected_new_objects:1,retained_and_fully_emitted:[{module:p.module,path:root+"/"+op,pin:p.object}],retained_archives:[{path:root+"/"+outerName,pin:outerPin},{path:root+"/"+innerName,pin:innerPin}],object_count:1,object_bytes:488872,result:{path:root+"/COPY_ONLY_RUN_NORMALIZE_RESULT.json",pin:copyResultPin},scope:"ORIGINAL_RUN_NORMALIZE_OBJECT_AND_ARCHIVES_FULL_CLOUD_BYTES",archive_acquisitions:1}};
 put(P.omission_inventory_path,inventory);
 const results=[],uninvoked=[],typed=[],fresh=[],sourceRaw={},driverRaw={};
 for(const t of P.targets){
  sourceRaw[t.index]="-- SYNTHETIC SOURCE "+t.index+", NEVER COMPILED\n";driverRaw[t.index]="-- SYNTHETIC DRIVER "+t.index+", NEVER COMPILED\n";
  t.source=textPin(sourceRaw[t.index]);t.driver.source=textPin(driverRaw[t.index]);
  const target={module:t.module,source:t.source,role:t.role,index:t.index,imports:t.imports,public_type_audit:t.driver,evidence_kind:t.evidence_kind};
  sourceTargets.push(target);t.whole_target_digest=dig(target);
 }
 for(const t of P.targets){
  const f="source_"+t.index,blocked=t.imports.filter(n=>!P.official_sdk_modules.includes(n)&&!ready.has(n));
  if(blocked.length||options.emptyUninvoked===t.index){const u={index:t.index,module:t.module,source:t.source,role:t.role,status:"EXPLICIT_UNINVOKED",blocked_imports:blocked,compiler_invocations:0};put(f+"/UNINVOKED.json",u);uninvoked.push(u);continue;}
  const lean="/synthetic/native311-runtime-"+origin.run_id+"/lean-4.19.0-linux/bin/lean",out="/synthetic/p196-original-guard23-"+origin.run_id;
  const command=[lean,"-j","1","-o",out+"/"+t.source_object_path,t.relative_source];
  put(f+"/SOURCE_CONSUMED.json",{status:"CONSUMED_BEFORE_PROCESS_ENTRY",target:sourceTargets[t.index],limits:P.limits,role:t.role,historical_object_reused:false,reentry_allowed:false,unknown_outcome_requires_preservation:true,command});
  put(f+"/PROCESS_STARTED.json",{role:t.role,module:t.module,source:t.source,pid:1000+t.index,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1});
  put(t.source_path,sourceRaw[t.index]);
  const sourceStatus=options.sourceFail===t.index?"REJECTED":options.sourceTimeout===t.index?"TIMEOUT":"PASS";
  const sout=sourceStatus==="PASS"?audit(t.ordered_audits):"SYNTHETIC source failure\n",serr="";
  const sourceOutPin=put(f+"/STDOUT.txt",sout),sourceErrPin=put(f+"/STDERR.txt",serr);
  const sr={schema:"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1",module:t.module,source:t.source,role:t.role,limits:P.limits,exit_code:sourceStatus==="PASS"?0:1,elapsed_seconds:0.1,original_invocations:1,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1,historical_object_reused:false,historical_registry_or_ledger_writes:0,status:sourceStatus,adoptable_object:sourceStatus==="PASS",stdout:st(sourceOutPin),stderr:st(sourceErrPin)};
  const q={index:t.index,module:t.module,source:t.source,role:t.role,original:sr,status:sourceStatus,usable_fresh_object:false,historical_object_reused:false,historical_registry_or_ledger_writes:0,evidence_kind:t.evidence_kind};
  if(sourceStatus==="PASS"){
   sr.candidate_object=put(t.source_object_path,makeBlob(300+t.index,50+t.index));sr.printed_axioms=t.ordered_audits.map(declaration=>({declaration,axioms:[]}));
   const tc=[lean,"-j","1","-o",out+"/"+t.type_folder+"/Audit.olean",t.driver.relative_source];
   put(t.type_folder+"/AUDIT_ENTRY.json",{schema:"P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",source:t.driver.source,limits:P.limits,command:tc,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false,automatic_retry_allowed:false});
   put(t.type_folder+"/AUDIT.lean.txt",driverRaw[t.index]);
   const typeStatus=options.typeFail===t.index?"REJECTED":options.typeTimeout===t.index?"TIMEOUT":"PASS";
   const typeOut=put(t.type_folder+"/STDOUT.txt",typeStatus==="PASS"?audit(t.driver.audits):"SYNTHETIC imported failure\n"),typeErr=put(t.type_folder+"/STDERR.txt","");
   const ar={schema:"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",source:t.driver.source,command:tc,limits:P.limits,public_type_count:t.driver.public_type_count,structure_field_count:t.driver.structure_field_count||0,exit_code:typeStatus==="PASS"?0:1,elapsed_seconds:0.1,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false,status:typeStatus,stdout:typeOut,stderr:typeErr};
   if(typeStatus==="PASS"){ar.printed_axioms=t.driver.audits.map(declaration=>({declaration,axioms:[]}));put(t.type_folder+"/Audit.olean",makeBlob(128+t.index,80+t.index));q.usable_fresh_object=true;ready.add(t.module);fresh.push({module:t.module,fresh:{object:sr.candidate_object,source:t.source,index:t.index,origin:"ORIGINAL_GUARD23_SOURCE_BUILD"}});}
   else q.status="IMPORT_TYPE_AUDIT_REJECTED";
   put(t.type_folder+"/RECEIPT.json",ar);q.imported_type_audit=ar;typed.push(ar);
  }
  put(f+"/RECEIPT.json",sr);put(f+"/QUALIFIED_RECEIPT.json",q);results.push(q);
 }
 P.manifest=put("MANIFEST.json",{schema:"SYNTHETIC_MANIFEST_ONLY",task:P.task,build_order:sourceTargets,counts:P.counts});
 P.selection=put("SELECTION.json",{schema:"SYNTHETIC_SELECTION_ONLY",targets:sourceTargets});
 P.frozen.authority=put("AUTHORITY.json",{schema:"SYNTHETIC_AUTHORITY_ONLY",authorized:true});
 const act={schema:"P196_ORIGINAL_GUARD_ACTIVATION_V1",status:"ROOT_ACTIVATED",task:P.task,controller:P.frozen.controller,authority:P.frozen.authority,manifest:P.manifest,selection:P.selection,workflow:P.frozen.workflow,stage_commit:origin.stage_commit,automatic_retry_allowed:false};
 const actPin=put("ACTIVATE.json",act);
 put("ACTIVATION_CUSTODY.json",{whole_activation:act,stage_files:[{path:P.checkpoint_root+"/CONTROLLER.py",pin:P.frozen.controller},{path:P.checkpoint_root+"/AUTHORITY.json",pin:P.frozen.authority},{path:P.checkpoint_root+"/MANIFEST.json",pin:P.manifest},{path:P.checkpoint_root+"/SELECTION.json",pin:P.selection},{path:P.workflow_path,pin:P.frozen.workflow}],activation_commit:origin.activation_commit,stage_commit:origin.stage_commit,run_id:origin.run_id,run_attempt:1,compiler_invocations:0,controller:P.frozen.controller,authority:P.frozen.authority,workflow:P.frozen.workflow,whole_run_metadata:{id:origin.run_id,head_sha:origin.activation_commit,event:"push",head_branch:"main",run_attempt:1,run_number:1,repository:{full_name:P.repository},path:P.workflow_path},whole_activation_commit:{sha:origin.activation_commit,parents:[{sha:origin.stage_commit}],files:[{filename:P.activation_path,status:"added",sha:actPin.git_blob}]}});
 put("RUNTIME.json",{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const allRestored=restored.concat([cr]),native=allRestored.filter(x=>x.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS"),external=allRestored.filter(x=>x.kind==="ROOT361_ORIGINAL_NAMED_AUDITS");
 const common={guard22_snapshot:P.guard22_snapshot,prior_descriptor:P.prior_descriptor,saved_git_objects_copied:37,root361_saved_objects_copied:24,first_carrier_objects_copied:1,copy_only_run_normalize_result:copyResult,copy_only_run_normalize_counts:copyCounts,new_external_archive_acquisitions:1,root361_new_full_public_type_audits:0,restored_provider_compiler_invocations:0,prior_passed_type_audit_reexecutions:0,global_prior_qualification_scope_unchanged:true,outside_required_cone_qualification:P.global_qualification_policy,historical_registry_or_ledger_writes:0,old_original_endpoint_requests:0,old_archive_downloads:0,quarantined_original_objects_copied:0,quarantined_original_proof_recompilations:0};
 put("BATCH_RECEIPT.json",{schema:"P196_ORIGINAL_GUARD23_COMPLETE_BATCH_V1",...common,task:P.task,selection:P.selection,manifest:P.manifest,run_id:origin.run_id,head:origin.activation_commit,attempt:1,results,uninvoked,restored_original_cache:allRestored,saved_git_restored_original_cache:restored,first_carrier_import_original_cache:[cr],dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:results.length,source_compiler_invocations:results.length,imported_type_audit_compiler_invocations:typed.length,imported_type_audit_results:typed,prior_fresh_objects_copied:native.length,root361_objects_copied:external.length,root361_restored_original_cache:external,quarantined_imported_type_audit_compiler_invocations:0,automatic_retry_allowed:false,separate_official_object_checker:false});
 put("FRESH_CACHE_MANIFEST.json",{schema:"P196_ORIGINAL_GUARD23_FRESH_CACHE_V1",...common,native_restored_rows:native,root361_restored_rows:external,restored_rows:allRestored,saved_git_restored_rows:restored,first_carrier_import_rows:[cr],prior_ready_object_count:38,copied_dependency_count:38,native_objects_copied:13,root361_objects_copied:25,required_prior_object_bytes:29677440,dependency_compiler_invocations:0,rows:[],verified_new_guard_objects:fresh});
 const input={schema:"P196_GUARD23_ORIGINAL_RESULT_INPUT_V1",custody_mode:"ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED",origin,members:[],omission_markers:expected.map(r=>({...r,artifact_bytes_retained:true,catalogue:P.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"}))};
 const refresh=()=>{input.members=Array.from(C,([path,pin])=>({path,pin}));return input;};
 const readMember=async(path,size)=>{readLog.push(path);if(!M.has(path))throw Error("No synthetic byte payload "+path);return M.get(path);};
 return{plan:P,planRaw:JSON.stringify(P,null,2)+"\n",input:refresh(),readMember,readLog,members:M,catalogue:C,put,refresh,json:path=>JSON.parse(H.decodeUtf8Strict(M.get(path))),del:path=>{M.delete(path);C.delete(path);},qualification:"SYNTHETIC_ONLY: fabricated bytes and plan pins; no actual outcome, Lean code, archive parser, provider or endpoint executed."};
}

