function makeGuard35Added34Synthetic(template){
 const clone=x=>JSON.parse(JSON.stringify(x)),P={adopted_guard34:clone(template),limits:{cpu_seconds:60,memory_bytes:134217728},official_sdk_modules:[]};
 const ap=P.adopted_guard34,files=new Map(),pinText=s=>textPin(s),setText=(path,s)=>{const b=utf8(s);files.set(path,b);return bytesPin(b);},setJSON=(path,x)=>setText(path,canonical(x)+"\n");
 const syntheticPin=s=>pinText("SYNTHETIC_GUARD35_FIXTURE "+s+"\n");
 const scopes=["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","guard33_consumption_snapshot","saved_affine_snapshot"];
 for(const name of scopes)P[name]={fixture:name,identity:syntheticPin(name)};
 P.runtime={archive:syntheticPin("runtime archive"),executable:syntheticPin("runtime executable"),hydration_pin:syntheticPin("runtime hydration"),version:"SYNTHETIC_NO_EXECUTION"};
 const deps=[...new Set(ap.providers.flatMap(p=>p.imports))],restored=Array.from({length:54},(_,i)=>({index:i,module:deps[i]||"Synthetic.Prior"+i,object:syntheticPin("prior "+i),kind:"SYNTHETIC_PRIOR_SCOPE"})),ready=new Set(restored.map(r=>r.module));
 const members=[],qualified=[],types=[],consumed=[],origin={run_id:350001,job_id:350002,activation_commit:"a".repeat(40),attempt:1},uninvokedIndices=[3,4,5,6,7,8,9,10,11,12,13,14,17,18];
 const uninvoked=uninvokedIndices.map(i=>({index:i,source:syntheticPin("uninvoked "+i)}));
 const targetRows=[];
 for(let j=0;j<4;j++){
  const p=ap.providers[j],oi=[0,1,15,16][j],prefix="adopted_guard34_evidence/source_"+oi+"/";
  p.source=setText(ap.source_paths[j],"-- SYNTHETIC fixture source "+j+"\n");
  p.driver=setText(ap.driver_paths[j],"-- SYNTHETIC fixture driver "+j+"\n");
  const body=new Uint8Array(p.object.bytes);body.fill(41+j);files.set(p.retained_path,body);p.object=bytesPin(body);
  p.ordered_audits=Array.from({length:[2,6,2,1][j]},(_,i)=>"Synthetic.Copy"+j+".audit"+i);
  p.public_type_count=[2,6,3,1][j];p.original_index=oi;p.index=54+j;p.archive_acquisitions=0;
  p.original_run={run_id:origin.run_id,job_id:origin.job_id,head:origin.activation_commit,attempt:1};
  const names=p.ordered_audits,stdout=names.map(n=>"'"+n+"' does not depend on any axioms").join("\n")+"\n",outPin=syntheticPin("unused"),reports=names.map(declaration=>({declaration,axioms:[]}));
  const stdoutPin=pinText(stdout),emptyPin=pinText(""),command=["SYNTHETIC_NO_PROCESS"];
  const sr={schema:"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1",status:"PASS",source:p.source,candidate_object:p.object,exit_code:0,adoptable_object:true,original_invocations:1,new_guard_source_compiler_invocations:1,dependency_cache_compiler_invocations:0,historical_object_reused:false,limits:P.limits,stdout:stdoutPin,stderr:emptyPin,printed_axioms:reports};
  const tr={schema:"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",status:"PASS",exit_code:0,public_type_count:p.public_type_count,structure_field_count:0,accepted_provider_source_invocations:0,original_subject_proof_recompilations:0,source:p.driver,limits:P.limits,command,stdout:stdoutPin,stderr:emptyPin,printed_axioms:reports};
  const target={index:oi,module:p.module,source:p.source,imports:p.imports};targetRows.push(target);
  const cr={status:"CONSUMED_BEFORE_PROCESS_ENTRY",target,reentry_allowed:false,unknown_outcome_requires_preservation:true};
  const st={module:p.module,source:p.source,new_guard_source_compiler_invocations:1,dependency_cache_compiler_invocations:0,pid:100+j};
  const te={schema:"P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",source:p.driver,command,limits:P.limits,automatic_retry_allowed:false};
  const qr={index:oi,module:p.module,source:p.source,status:"PASS",usable_fresh_object:true,original:sr,imported_type_audit:tr};
  const values={consumed:cr,started:st,source_receipt:sr,qualified_receipt:qr,source_stdout:stdout,source_stderr:"",type_receipt:tr,type_entry:te,type_stdout:stdout,type_stderr:""};
  p.evidence={};ap.evidence[j]={};
  for(const [name,v]of Object.entries(values)){const path=prefix+name+".original",pin=typeof v==="string"?setText(path,v):setJSON(path,v);p.evidence[name]=pin;ap.evidence[j][name]={path,pin};}
  p.original_object_member={path:"source_"+oi+"/"+p.module.split(".").pop()+".olean",pin:p.object};
  p.original_members=[
   {path:"source_"+oi+"/SOURCE.lean.txt",pin:p.source},
   {path:"source_"+oi+"/SOURCE_CONSUMED.json",pin:p.evidence.consumed},
   {path:"source_"+oi+"_public_types/AUDIT.lean.txt",pin:p.driver},
   {path:"source_"+oi+"_public_types/AUDIT_ENTRY.json",pin:p.evidence.type_entry},
   {path:"source_"+oi+"_public_types/Audit.olean",pin:syntheticPin("audit object "+j)},
   {path:"source_"+oi+"_public_types/RECEIPT.json",pin:p.evidence.type_receipt},
   {path:"source_"+oi+"_public_types/STDERR.txt",pin:p.evidence.type_stderr},
   {path:"source_"+oi+"_public_types/STDOUT.txt",pin:p.evidence.type_stdout},
   p.original_object_member,
   {path:"source_"+oi+"/PROCESS_STARTED.json",pin:p.evidence.started},
   {path:"source_"+oi+"/QUALIFIED_RECEIPT.json",pin:p.evidence.qualified_receipt},
   {path:"source_"+oi+"/RECEIPT.json",pin:p.evidence.source_receipt},
   {path:"source_"+oi+"/STDERR.txt",pin:p.evidence.source_stderr},
   {path:"source_"+oi+"/STDOUT.txt",pin:p.evidence.source_stdout}
  ];
  members.push(...p.original_members);qualified.push(qr);types.push(tr);
  consumed.push({index:oi,module:p.module,source:p.source,marker:p.evidence.consumed,reentry_allowed:false});
 }
 const rejected={index:2,module:"Synthetic.Rejected",source:syntheticPin("rejected"),status:"REJECTED",original:{status:"REJECTED"}};
 consumed.splice(2,0,{index:2,module:rejected.module,source:rejected.source,marker:syntheticPin("rejected consumed"),reentry_allowed:false});
 ap.original_targets=targetRows;ap.original_manifest=syntheticPin("original manifest");
 ap.original_partition={admissions:ap.providers.map(p=>({index:p.original_index,module:p.module,source:p.source,object:p.object})),rejected:[rejected],consumed,uninvoked_sources:uninvoked.map(x=>x.source)};
 const zeroFields=["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"],shared=Object.fromEntries(scopes.map(k=>[k,P[k]]));
 const batch={schema:"P196_ORIGINAL_GUARD34_COMPLETE_BATCH_V1",run_id:origin.run_id,head:origin.activation_commit,attempt:1,manifest:ap.original_manifest,restored_original_cache:restored,results:[qualified[0],qualified[1],rejected,qualified[2],qualified[3]],uninvoked,imported_type_audit_results:types,source_compiler_invocations:5,new_guard_source_compiler_invocations:5,imported_type_audit_compiler_invocations:4,restored_provider_compiler_invocations:0,dependency_cache_compiler_invocations:0,...shared,...Object.fromEntries(zeroFields.map(k=>[k,0]))};
 const cache={schema:"P196_ORIGINAL_GUARD34_FRESH_CACHE_V1",restored_rows:restored,rows:[],verified_new_guard_objects:ap.providers.map(p=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD34_SOURCE_BUILD"}})),...shared,...Object.fromEntries(zeroFields.map(k=>[k,0]))};
 const runtime={archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0};
 for(const [name,v]of [["batch",batch],["cache",cache],["runtime",runtime]])ap.authorities[name].pin=setJSON(ap.authorities[name].path,v);
 for(const name of ["batch","cache","runtime"])members.push({path:"control_evidence/"+({batch:"BATCH_RECEIPT",cache:"FRESH_CACHE_MANIFEST",runtime:"RUNTIME"})[name]+".json",pin:ap.authorities[name].pin});
 while(members.length<375)members.push({path:"SYNTHETIC_member_"+members.length+".txt",pin:syntheticPin("member "+members.length)});
 const inventory={counts:{files:375,chunks:824,raw_bytes:18966501,binary_files:24},files:members,published_unique_blobs:Array.from({length:328},(_,i)=>syntheticPin("published "+i))};
 ap.authorities.inventory.pin=setJSON(ap.authorities.inventory.path,inventory);
 const custody={schema:"P196_GUARD34_ROOT_ORIGINAL_CUSTODY_V1",status:"COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION",root_authenticated_original_custody:true,complete_output_inventory:true,run_id:origin.run_id,job_id:origin.job_id,activation_commit:origin.activation_commit,attempt:1,manifest:ap.original_manifest,inventory:ap.authorities.inventory.pin,batch:ap.authorities.batch.pin,cache:ap.authorities.cache.pin,execution_facts:{original_endpoint_reacquisitions:0,original_run_reexecutions:0,artifact_archive_downloads:0,restored_provider_compiler_invocations:0}};
 ap.authorities.custody.pin=setJSON(ap.authorities.custody.path,custody);
 ap.observation=syntheticPin("closed observation");ap.observer_peer=syntheticPin("closed peer");
 const admissions=ap.providers.map(p=>({index:p.original_index,module:p.module,source:p.source,object:p.object,driver:p.driver,status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",public_types:p.public_type_count,ordered_source_audits:p.ordered_audits,ordered_type_audits:p.ordered_audits,evidence:p.evidence,object_member:p.original_object_member}));
 const adoption={schema:"P196_GUARD34_ROOT_ORIGINAL_PARTITION_ADOPTION_V1",status:"VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS",origin,comparisons:2614,findings:[],original_provider_count:54,provider_count_after_admission:58,source_and_type_admissions:admissions,rejected_sources:[rejected],consumed,uninvoked,provider_recompilations:0,new_external_archive_acquisitions:0,new_original_object_bytes:1188328,custody:ap.authorities.custody.pin,inventory:ap.authorities.inventory.pin,observer_result:ap.observation,observer_peer:ap.observer_peer};
 ap.authorities.adoption.pin=setJSON(ap.authorities.adoption.path,adoption);
 for(let j=0;j<4;j++)ap.providers[j].qualification={document:ap.authorities.adoption.pin,path:["source_and_type_admissions",j],whole_row_digest:pinText(canonical(admissions[j])+"\n"),new_public_type_credit:0};
 ap.retained=ap.providers.map(p=>({path:p.retained_path,pin:p.object}));
 ap.expected_records=ap.providers.map(p=>({index:p.index,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,original_public_types:p.public_type_count,original_ordered_audits:p.ordered_audits,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:{path:p.retained_path,pin:p.object},new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0}));
 ap.descriptor=setJSON(ap.descriptor_path,{providers:ap.providers,original_targets:ap.original_targets,original_partition:ap.original_partition,original_manifest:ap.original_manifest});
 ap.expected_result={schema:"P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",descriptor:ap.descriptor,original_adoption:ap.authorities.adoption.pin,copies:ap.expected_records,retained_and_fully_emitted:ap.retained,counts:template.expected_result.counts,original_qualification_scope_unchanged:true,new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0};
 const resultPin=setJSON(ap.result_path,ap.expected_result);
 ap.expected_records.forEach((r,j)=>setJSON(ap.restore_receipt_paths[j],r));
 const cloudInventory={adopted_guard34_saved_objects:{objects:ap.retained.map(r=>({...r,retained:true,fully_emitted:true})),copy_result:resultPin,complete:true}};
 return {P,files,restored,ready,cloudInventory,expectedPrior:[],priorWitnesses:new Map(),setText,setJSON,scope:"SYNTHETIC_ADDED34_BLOCK_ONLY_NO_REAL_CUSTODY"};
}
