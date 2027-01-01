
function addGuard33SyntheticSavedObjects(P,H,put,restored){
 const ap=P.adopted_guard32,clone=x=>JSON.parse(JSON.stringify(x)),pin=x=>H.textPin(JSON.stringify(x,null,2)+"\n"),records=[],qualified=[],typeResults=[],admissions=[],files=[];
 const audit=names=>names.map(n=>"'"+n+"' depends on axioms: []\n").join("");
 const at=(j,n)=>"adopted_guard32_evidence/source_"+ap.providers[j].original_index+"/"+n+".original";
 const origin={run_id:900031,job_id:900032,activation_commit:"c".repeat(40),attempt:1};
 const evs=[];
 for(let j=0;j<4;j++){
  const p=ap.providers[j],prefix="source_"+p.original_index,tf=prefix+"_public_types";
  p.source=put(ap.source_paths[j],"-- SYNTHETIC prior32 source "+j+"; never compiled\n");
  p.driver=put(ap.driver_paths[j],"-- SYNTHETIC prior32 full-type driver "+j+"; never compiled\n");
  p.object=put(p.retained_path,Uint8Array.from({length:p.object.bytes},(_,i)=>(i+j*31)%251));
  const target=clone(ap.original_targets[j]);target.source=p.source;target.public_type_audit.source=p.driver;ap.original_targets[j]=target;
  const sout=put(at(j,"source_stdout"),audit(p.ordered_audits)),serr=put(at(j,"source_stderr"),"");
  const tout=put(at(j,"type_stdout"),audit(p.ordered_audits)),terr=put(at(j,"type_stderr"),"");
  const command=["/synthetic/original32/lean","-j","1","-o","Audit.olean","Audit.lean"];
  const sr={schema:"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1",status:"PASS",exit_code:0,module:p.module,source:p.source,candidate_object:p.object,adoptable_object:true,original_invocations:1,new_guard_source_compiler_invocations:1,dependency_cache_compiler_invocations:0,limits:P.limits,historical_object_reused:false,stdout:sout,stderr:serr,printed_axioms:p.ordered_audits.map(declaration=>({declaration,axioms:[]}))};
  const tr={schema:"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",status:"PASS",exit_code:0,source:p.driver,command,public_type_count:p.public_type_count,structure_field_count:0,limits:P.limits,accepted_provider_source_invocations:0,original_subject_proof_recompilations:0,stdout:tout,stderr:terr,printed_axioms:p.ordered_audits.map(declaration=>({declaration,axioms:[]}))};
  const qr={index:p.original_index,module:p.module,source:p.source,role:"new_guard_source",status:"PASS",usable_fresh_object:true,original:sr,imported_type_audit:tr};
  const consumed={status:"CONSUMED_BEFORE_PROCESS_ENTRY",target,reentry_allowed:false,unknown_outcome_requires_preservation:true};
  const started={module:p.module,source:p.source,pid:2000+j,new_guard_source_compiler_invocations:1,dependency_cache_compiler_invocations:0};
  const entry={schema:"P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",source:p.driver,command,limits:P.limits,automatic_retry_allowed:false};
  const values={consumed,started,source_receipt:sr,qualified_receipt:qr,type_receipt:tr,type_entry:entry};
  p.evidence={consumed:put(at(j,"consumed"),consumed),started:put(at(j,"started"),started),source_receipt:put(at(j,"source_receipt"),sr),qualified_receipt:put(at(j,"qualified_receipt"),qr),source_stdout:sout,source_stderr:serr,type_receipt:put(at(j,"type_receipt"),tr),type_entry:put(at(j,"type_entry"),entry),type_stdout:tout,type_stderr:terr};
  ap.evidence[j]=Object.fromEntries(Object.entries(p.evidence).map(([n,pin])=>[n,{path:at(j,n),pin}]));
  p.original_object_member={path:prefix+"/"+p.module.split(".").pop()+".olean",pin:p.object};
  p.original_members=[
   {path:prefix+"/SOURCE.lean.txt",pin:p.source},{path:tf+"/AUDIT.lean.txt",pin:p.driver},p.original_object_member,
   {path:tf+"/Audit.olean",pin:H.textPin("SYNTHETIC original type object "+j)},
   ...Object.entries(p.evidence).map(([n,pin])=>({path:n==="consumed"?prefix+"/SOURCE_CONSUMED.json":n==="started"?prefix+"/PROCESS_STARTED.json":n==="qualified_receipt"?prefix+"/QUALIFIED_RECEIPT.json":n==="source_receipt"?prefix+"/RECEIPT.json":n==="type_receipt"?tf+"/RECEIPT.json":n==="type_entry"?tf+"/AUDIT_ENTRY.json":(n.startsWith("source_")?prefix:tf)+"/"+n.split("_").pop().toUpperCase()+".txt",pin}))
  ];
  files.push(...p.original_members);
  ap.original_partition.consumed[ap.original_partition.consumed.findIndex(r=>r.index===p.original_index)]={index:p.original_index,module:p.module,source:p.source,marker:p.evidence.consumed,reentry_allowed:false};
  const row={index:p.original_index,module:p.module,source:p.source,object:p.object,driver:p.driver,status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",public_types:p.public_type_count,ordered_source_audits:p.ordered_audits,ordered_type_audits:p.ordered_audits,evidence:p.evidence,object_member:p.original_object_member};
  p.qualification.whole_row_digest=H.textPin(H.canonical(row)+"\n");
  admissions.push(row);qualified.push(qr);typeResults.push(tr);evs.push(values);
 }
 const b={schema:"P196_ORIGINAL_GUARD32_COMPLETE_BATCH_V1",run_id:origin.run_id,head:origin.activation_commit,attempt:1,manifest:ap.original_manifest,restored_original_cache:restored,results:[...qualified.slice(0,3),{index:3,status:"REJECTED"},{index:4,status:"REJECTED"},qualified[3]],uninvoked:ap.original_partition.uninvoked_sources.map((source,j)=>({index:[5,6,7,8,9,10,11,12,13,14,16][j],source})),source_compiler_invocations:6,new_guard_source_compiler_invocations:6,imported_type_audit_compiler_invocations:4,restored_provider_compiler_invocations:0,dependency_cache_compiler_invocations:0,imported_type_audit_results:typeResults};
 const k={schema:"P196_ORIGINAL_GUARD32_FRESH_CACHE_V1",restored_rows:restored,rows:[],verified_new_guard_objects:ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD32_SOURCE_BUILD"}}))};
 for(const r of [b,k]){
  for(const key of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"])r[key]=0;
  for(const key of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","saved_affine_snapshot"])r[key]=P[key];
 }
 const runtime={archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0};
 for(const [name,v]of [["batch",b],["cache",k],["runtime",runtime]])ap.authorities[name].pin=put(ap.authorities[name].path,v);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])files.push({path,pin:ap.authorities[name].pin});
 while(files.length<315)files.push({path:"synthetic_original32_unused/member_"+files.length+".txt",pin:H.textPin("SYNTHETIC UNUSED ORIGINAL MEMBER")});
 const inventory={counts:{files:315,chunks:698,raw_bytes:16239878,binary_files:20},published_unique_blobs:Array.from({length:279},(_,index)=>({index,synthetic:true})),files};
 ap.authorities.inventory.pin=put(ap.authorities.inventory.path,inventory);
 const custody={schema:"P196_GUARD32_ROOT_ORIGINAL_CUSTODY_V1",status:"COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION",run_id:origin.run_id,job_id:origin.job_id,activation_commit:origin.activation_commit,attempt:1,root_authenticated_original_custody:true,complete_output_inventory:true,inventory:ap.authorities.inventory.pin,batch:ap.authorities.batch.pin,cache:ap.authorities.cache.pin,manifest:ap.original_manifest,execution_facts:{original_endpoint_reacquisitions:0,original_run_reexecutions:0,artifact_archive_downloads:0,restored_provider_compiler_invocations:0}};
 ap.authorities.custody.pin=put(ap.authorities.custody.path,custody);
 const adoption={schema:"P196_GUARD32_ROOT_ORIGINAL_PARTITION_ADOPTION_V1",status:"VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS",comparisons:2106,findings:[],origin,custody:ap.authorities.custody.pin,inventory:ap.authorities.inventory.pin,observer_result:ap.observation,observer_peer:ap.observer_peer,original_provider_count:50,provider_count_after_admission:54,source_and_type_admissions:admissions,rejected_sources:[{index:3},{index:4}],consumed:ap.original_partition.consumed,uninvoked:ap.original_partition.uninvoked_sources.map(source=>({source})),provider_recompilations:0,new_external_archive_acquisitions:0,new_original_object_bytes:2132680};
 ap.authorities.adoption.pin=put(ap.authorities.adoption.path,adoption);
 P.guard32_consumption_snapshot={...P.guard32_consumption_snapshot,...Object.fromEntries(Object.entries(ap.authorities).map(([name,r])=>[name,r.pin]))};
 const d={schema:"P196_GUARD33_ADOPTED_GUARD32_OBJECT_DESCRIPTOR_V1",providers:ap.providers,original_targets:ap.original_targets,original_partition:ap.original_partition,original_manifest:ap.original_manifest,authorities:P.guard32_consumption_snapshot};
 for(let j=0;j<4;j++){
  const p=ap.providers[j];p.qualification.document=ap.authorities.adoption.pin;
  const r=clone(ap.expected_records[j]);
  for(const key of ["source","object","imports"])r[key]=p[key];
  r.original_qualification_locator.document=p.qualification.document;r.original_qualification_digest=p.qualification.whole_row_digest;
  r.original_driver=p.driver;r.original_qualified_receipt=p.evidence.qualified_receipt;r.retained_and_fully_emitted={path:p.retained_path,pin:p.object};
  put(ap.restore_receipt_paths[j],r);records.push(r);
 }
 ap.descriptor=put(ap.descriptor_path,d);ap.expected_records=records;
 ap.retained=ap.providers.map(p=>({path:p.retained_path,pin:p.object}));
 ap.expected_result={...ap.expected_result,descriptor:ap.descriptor,original_adoption:ap.authorities.adoption.pin,copies:records,retained_and_fully_emitted:ap.retained};
 const resultPin=put(ap.result_path,ap.expected_result);
 return{records,result:ap.expected_result,inventory:{objects:ap.retained.map(r=>({...r,retained:true,fully_emitted:true})),copy_result:resultPin,complete:true}};
}
