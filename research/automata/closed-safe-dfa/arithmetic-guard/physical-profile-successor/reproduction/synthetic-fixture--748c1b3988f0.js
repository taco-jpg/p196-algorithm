function addGuard26SyntheticSavedObject(P,H,put,restored){
 const clone=x=>JSON.parse(JSON.stringify(x)),ap=P.adopted_guard25,p=ap.provider;
 const originalBytes=Uint8Array.from({length:933704},(_,j)=>(j*7+19)%251);
 p.source=put(ap.source_path,"-- SYNTHETIC SAVED25 SOURCE; NEVER COMPILED\n");
 p.driver=put(ap.driver_path,"-- SYNTHETIC SAVED25 DRIVER; NEVER COMPILED\n");
 p.object=put(ap.retained.path,originalBytes);ap.retained={path:ap.retained.path,pin:p.object};
 const reports=p.ordered_audits.map(declaration=>({declaration,axioms:[]}));
 const audit=p.ordered_audits.map(n=>"'"+n+"' depends on axioms: []\n").join("");
 const sr={status:"PASS",exit_code:0,source:p.source,candidate_object:p.object,printed_axioms:reports};
 const tr={status:"PASS",exit_code:0,source:p.driver,public_type_count:10,printed_axioms:reports};
 const q={status:"PASS",usable_fresh_object:true,module:p.module,source:p.source,original:sr,imported_type_audit:tr};
 const data={consumed:{target:{source:p.source}},started:{module:p.module},source_receipt:sr,qualified_receipt:q,source_stdout:audit,source_stderr:"",type_receipt:tr,type_entry:{source:p.driver},type_stdout:audit,type_stderr:""};
 for(const [name,v]of Object.entries(data)){p.evidence[name]=put(ap.evidence[name].path,v);ap.evidence[name].pin=p.evidence[name];}
 const admitted={module:p.module,source:p.source,object:p.object,original_public_types:10,original_audits:6};
 const docs={adoption:{status:"COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED",source_and_type_admissions:[admitted],provider_recompilations:0},custody:{kind:"SYNTHETIC_ROOT25"},inventory:{kind:"SYNTHETIC_INVENTORY25"},batch:{results:[q],restored_original_cache:clone(restored)},cache:{restored_rows:clone(restored)},runtime:{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0}};
 for(const [name,v]of Object.entries(docs))ap.authorities[name].pin=put(ap.authorities[name].path,v);
 p.qualification.document=ap.authorities.adoption.pin;p.qualification.whole_row_digest=H.textPin(H.canonical(admitted)+"\n");
 const r={...ap.expected_restore_record,source:p.source,object:p.object,original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:ap.retained};
 ap.expected_restore_record=r;const dp=H.textPin(H.canonical(r));ap.expected_restore_record_digest={sha256:dp.sha256,bytes:dp.bytes};
 ap.descriptor=put(ap.descriptor_path,{schema:"SYNTHETIC_ADDED25_DESCRIPTOR_ONLY",provider:p});
 const result={...ap.expected_result,descriptor:ap.descriptor,original_adoption:ap.authorities.adoption.pin,copies:[r],retained_and_fully_emitted:[ap.retained]};
 ap.expected_result=result;
 put(ap.restore_receipt_path,r);const resultPin=put(ap.result_path,result);
 return{record:r,result,inventory:{...ap.retained,retained:true,fully_emitted:true,copy_result:resultPin,complete:true}};
}

function addGuard27SyntheticSavedObject(P,H,put,restored){
 const clone=x=>JSON.parse(JSON.stringify(x)),ap=P.adopted_guard26,p=ap.provider;
 const originalBytes=Uint8Array.from({length:532760},(_,j)=>(j*7+19)%251);
 p.source=put(ap.source_path,"-- SYNTHETIC SAVED26 SOURCE; NEVER COMPILED\n");
 p.driver=put(ap.driver_path,"-- SYNTHETIC SAVED26 DRIVER; NEVER COMPILED\n");
 p.object=put(ap.retained.path,originalBytes);ap.retained={path:ap.retained.path,pin:p.object};
 const reports=p.ordered_audits.map(declaration=>({declaration,axioms:[]}));
 const audit=p.ordered_audits.map(n=>"'"+n+"' depends on axioms: []\n").join("");
 const sr={status:"PASS",exit_code:0,source:p.source,candidate_object:p.object,printed_axioms:reports};
 const tr={status:"PASS",exit_code:0,source:p.driver,public_type_count:8,printed_axioms:reports};
 const q={status:"PASS",usable_fresh_object:true,module:p.module,source:p.source,original:sr,imported_type_audit:tr};
 const data={consumed:{target:{source:p.source}},started:{module:p.module},source_receipt:sr,qualified_receipt:q,source_stdout:audit,source_stderr:"",type_receipt:tr,type_entry:{source:p.driver},type_stdout:audit,type_stderr:""};
 for(const [name,v]of Object.entries(data)){p.evidence[name]=put(ap.evidence[name].path,v);ap.evidence[name].pin=p.evidence[name];}
 const admitted={module:p.module,source:p.source,object:p.object,original_public_types:8,original_audits:3};
 const docs={adoption:{status:"COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED",source_and_type_admissions:[admitted],provider_recompilations:0},custody:{kind:"SYNTHETIC_ROOT26"},inventory:{kind:"SYNTHETIC_INVENTORY26"},batch:{results:[q],restored_original_cache:clone(restored)},cache:{restored_rows:clone(restored)},runtime:{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0}};
 for(const [name,v]of Object.entries(docs))ap.authorities[name].pin=put(ap.authorities[name].path,v);
 p.qualification.document=ap.authorities.adoption.pin;p.qualification.whole_row_digest=H.textPin(H.canonical(admitted)+"\n");
 const r={...ap.expected_restore_record,source:p.source,object:p.object,original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:ap.retained};
 ap.expected_restore_record=r;const dp=H.textPin(H.canonical(r));ap.expected_restore_record_digest={sha256:dp.sha256,bytes:dp.bytes};
 ap.descriptor=put(ap.descriptor_path,{schema:"SYNTHETIC_ADDED26_DESCRIPTOR_ONLY",provider:p});
 const result={...ap.expected_result,descriptor:ap.descriptor,original_adoption:ap.authorities.adoption.pin,copies:[r],retained_and_fully_emitted:[ap.retained]};
 ap.expected_result=result;
 put(ap.restore_receipt_path,r);const resultPin=put(ap.result_path,result);
 return{record:r,result,inventory:{...ap.retained,retained:true,fully_emitted:true,copy_result:resultPin,complete:true}};
}

function addGuard28SyntheticSavedObject(P,H,put,restored){
 const clone=x=>JSON.parse(JSON.stringify(x)),ap=P.adopted_guard27,p=ap.provider;
 const originalBytes=Uint8Array.from({length:601872},(_,j)=>(j*7+19)%251);
 p.source=put(ap.source_path,"-- SYNTHETIC SAVED27 SOURCE; NEVER COMPILED\n");
 p.driver=put(ap.driver_path,"-- SYNTHETIC SAVED27 DRIVER; NEVER COMPILED\n");
 p.object=put(ap.retained.path,originalBytes);ap.retained={path:ap.retained.path,pin:p.object};
 const reports=p.ordered_audits.map(declaration=>({declaration,axioms:[]}));
 const audit=p.ordered_audits.map(n=>"'"+n+"' depends on axioms: []\n").join("");
 const sr={status:"PASS",exit_code:0,source:p.source,candidate_object:p.object,printed_axioms:reports};
 const tr={status:"PASS",exit_code:0,source:p.driver,public_type_count:24,printed_axioms:reports};
 const q={status:"PASS",usable_fresh_object:true,module:p.module,source:p.source,original:sr,imported_type_audit:tr};
 const data={consumed:{target:{source:p.source}},started:{module:p.module},source_receipt:sr,qualified_receipt:q,source_stdout:audit,source_stderr:"",type_receipt:tr,type_entry:{source:p.driver},type_stdout:audit,type_stderr:""};
 for(const [name,v]of Object.entries(data)){p.evidence[name]=put(ap.evidence[name].path,v);ap.evidence[name].pin=p.evidence[name];}
 const admitted={module:p.module,source:p.source,object:p.object,original_public_types:24,original_audits:4};
 const docs={adoption:{status:"EXACT_ORIGINAL_PARTITION_ADOPTED",source_and_type_admissions:[admitted],provider_recompilations:0},custody:{kind:"SYNTHETIC_ROOT27"},inventory:{kind:"SYNTHETIC_INVENTORY27"},batch:{results:[q],restored_original_cache:clone(restored)},cache:{restored_rows:clone(restored)},runtime:{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0}};
 for(const [name,v]of Object.entries(docs))ap.authorities[name].pin=put(ap.authorities[name].path,v);
 p.qualification.document=ap.authorities.adoption.pin;p.qualification.whole_row_digest=H.textPin(H.canonical(admitted)+"\n");
 const r={...ap.expected_restore_record,source:p.source,object:p.object,original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:ap.retained};
 ap.expected_restore_record=r;const dp=H.textPin(H.canonical(r));ap.expected_restore_record_digest={sha256:dp.sha256,bytes:dp.bytes};
 ap.descriptor=put(ap.descriptor_path,{schema:"SYNTHETIC_ADDED27_DESCRIPTOR_ONLY",provider:p});
 const result={...ap.expected_result,descriptor:ap.descriptor,original_adoption:ap.authorities.adoption.pin,copies:[r],retained_and_fully_emitted:[ap.retained]};
 ap.expected_result=result;
 put(ap.restore_receipt_path,r);const resultPin=put(ap.result_path,result);
 return{record:r,result,inventory:{...ap.retained,retained:true,fully_emitted:true,copy_result:resultPin,complete:true}};
}

function addGuard29SyntheticSavedObject(P,H,put,restored){
 const clone=x=>JSON.parse(JSON.stringify(x)),ap=P.adopted_guard28,p=ap.provider;
 const originalBytes=Uint8Array.from({length:427312},(_,j)=>(j*7+19)%251);
 p.source=put(ap.source_path,"-- SYNTHETIC SAVED28 SOURCE; NEVER COMPILED\n");
 p.driver=put(ap.driver_path,"-- SYNTHETIC SAVED28 DRIVER; NEVER COMPILED\n");
 p.object=put(ap.retained.path,originalBytes);ap.retained={path:ap.retained.path,pin:p.object};
 const reports=p.ordered_audits.map(declaration=>({declaration,axioms:[]}));
 const audit=p.ordered_audits.map(n=>"'"+n+"' depends on axioms: []\n").join("");
 const sr={status:"PASS",exit_code:0,source:p.source,candidate_object:p.object,printed_axioms:reports};
 const tr={status:"PASS",exit_code:0,source:p.driver,public_type_count:18,printed_axioms:reports};
 const q={status:"PASS",usable_fresh_object:true,module:p.module,source:p.source,original:sr,imported_type_audit:tr};
 const data={consumed:{target:{source:p.source}},started:{module:p.module},source_receipt:sr,qualified_receipt:q,source_stdout:audit,source_stderr:"",type_receipt:tr,type_entry:{source:p.driver},type_stdout:audit,type_stderr:""};
 for(const [name,v]of Object.entries(data)){p.evidence[name]=put(ap.evidence[name].path,v);ap.evidence[name].pin=p.evidence[name];}
 const admitted={module:p.module,source:p.source,object:p.object,original_public_types:18,original_audits:4};
 const docs={adoption:{status:"EXACT_ORIGINAL_PARTITION_ADOPTED",source_and_type_admissions:[admitted],provider_recompilations:0,original_provider_count:41,provider_count_after_admission:42,consumed:[{},{}],rejected_sources:[{}],uninvoked:[{},{},{},{}],new_external_archive_acquisitions:0},custody:{kind:"SYNTHETIC_ROOT28"},inventory:{kind:"SYNTHETIC_INVENTORY28"},batch:{results:[q],restored_original_cache:clone(restored)},cache:{restored_rows:clone(restored)},runtime:{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0}};
 for(const [name,v]of Object.entries(docs))ap.authorities[name].pin=put(ap.authorities[name].path,v);
 p.qualification.document=ap.authorities.adoption.pin;p.qualification.whole_row_digest=H.textPin(H.canonical(admitted)+"\n");
 const r={...ap.expected_restore_record,source:p.source,object:p.object,original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:ap.retained};
 ap.expected_restore_record=r;const dp=H.textPin(H.canonical(r));ap.expected_restore_record_digest={sha256:dp.sha256,bytes:dp.bytes};
 ap.descriptor=put(ap.descriptor_path,{schema:"SYNTHETIC_ADDED28_DESCRIPTOR_ONLY",provider:p});
 const result={...ap.expected_result,descriptor:ap.descriptor,original_adoption:ap.authorities.adoption.pin,copies:[r],retained_and_fully_emitted:[ap.retained]};
 ap.expected_result=result;
 put(ap.restore_receipt_path,r);const resultPin=put(ap.result_path,result);
 return{record:r,result,inventory:{...ap.retained,retained:true,fully_emitted:true,copy_result:resultPin,complete:true}};
}

function addAffineSyntheticObjects(P,H,put){
 const ap=P.saved_affine,ev={},st=p=>({bytes:p.bytes,sha256:p.sha256});
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j];p.source=put(p.source_retained_path,"-- SYNTHETIC AFFINE SOURCE "+j+"; NEVER COMPILED\n");
  p.object=put(p.retained_path,Uint8Array.from({length:p.object.bytes},(_,i)=>(i*11+j+3)%251));
  p.original_row={...p.original_row,source:p.source,object:p.object};
  p.original_source_member.pin=p.source;p.original_object_member.pin=p.object;
 }
 const g=ap.providers[4],names=g.original_row.named_audits,audit=names.map(n=>"'"+n+"' depends on axioms: []\n").join("");
 const vals={"source_0/STDOUT.txt":"","source_0/STDERR.txt":"","fresh_guards_audit/STDOUT.txt":audit,"fresh_guards_audit/STDERR.txt":"","fresh_guards_audit/AUDIT.lean.txt":"-- SYNTHETIC NAMED AUDIT; NEVER COMPILED\n"};
 for(const r of ap.original_guard_evidence)if(r.original_path in vals){r.pin=put(r.path,vals[r.original_path]);ev[r.original_path]=r.pin;}
 const sr={status:"PASS",exit_code:0,role:"dependency_cache_rebuild",source:g.source,candidate_object:g.object,stdout:st(ev["source_0/STDOUT.txt"]),stderr:st(ev["source_0/STDERR.txt"])};
 const ar={status:"PASS",exit_code:0,public_type_count:0,stdout:st(ev["fresh_guards_audit/STDOUT.txt"]),stderr:st(ev["fresh_guards_audit/STDERR.txt"]),printed_axioms:names.map(declaration=>({declaration,axioms:[]}))};
 for(const [path,v]of [["source_0/RECEIPT.json",sr],["fresh_guards_audit/RECEIPT.json",ar]]){const r=ap.original_guard_evidence.find(x=>x.original_path===path);r.pin=put(r.path,v);ev[path]=r.pin;}
 g.original_row.source_receipt.pin=ev["source_0/RECEIPT.json"];g.original_row.artifact_audit_receipt.pin=ev["fresh_guards_audit/RECEIPT.json"];
 const original={status:"FOUR_ORIGINAL_COPIES_AND_FRESH_GUARDS_ARTIFACT_READY",original_archive_acquisitions:1,unchanged_guards_source_invocations:1,fresh_guards_import_audit_attempts:1,copied_provider_source_type_invocations:0,new_mathematical_credit:0,new_full_public_type_credit:0,original_copies:ap.providers.slice(0,4).map(p=>({module:p.module,source:p.source,object:p.object,status:"EXACT_ORIGINAL_OBJECT_COPIED",source_or_type_invocations:0,recomputed_key:p.original_row.original_accepted_key})),fresh_guards:{source_build_receipt:sr,named_artifact_audit:ar}};
 const members=ap.providers.flatMap(p=>[p.original_source_member,p.original_object_member]).concat(ap.original_guard_evidence.map(r=>({path:r.original_path,pin:r.pin})));
 const inventory={files:members},verification={comparisons:203,findings:[]},runtime={archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0};
 for(const [name,v]of Object.entries({original_result:original,inventory,verification,runtime}))ap.authorities[name].pin=put(ap.authorities[name].path,v);
 const custody={run_id:53064314278,job_id:164316522205,attempt:1,status:"completed",conclusion:"success",inventory:ap.authorities.inventory.pin,actual_result:ap.authorities.original_result.pin};
 ap.authorities.custody.pin=put(ap.authorities.custody.path,custody);
 const adoption={status:"FOUR_EXACT_ORIGINAL_COPIES_AND_ONE_FRESH_DEPENDENCY_ARTIFACT_READY",comparisons:203,findings:[],provider_count:5,object_bytes:2079136,new_mathematical_credit:0,new_full_type_credit:0,custody:ap.authorities.custody.pin,verification:ap.authorities.verification.pin,providers:ap.providers.map(p=>p.original_row)};
 ap.authorities.adoption.pin=put(ap.authorities.adoption.path,adoption);
 ap.expected_records=ap.providers.map((p,j)=>{
  p.qualification.document=ap.authorities.adoption.pin;p.qualification.whole_row_digest=H.textPin(H.canonical(p.original_row)+"\n");
  const r={...ap.expected_records[j],source:p.source,object:p.object,original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,retained_and_fully_emitted:{path:p.retained_path,pin:p.object}};
  put("restored_"+p.index+"/RESTORE_RECEIPT.json",r);return r;
 });
 ap.retained=ap.providers.map(p=>({path:p.retained_path,pin:p.object}));
 ap.descriptor=put(ap.descriptor_path,{schema:"SYNTHETIC_AFFINE_DESCRIPTOR",providers:ap.providers});
 ap.expected_result={...ap.expected_result,descriptor:ap.descriptor,original_adoption:ap.authorities.adoption.pin,copies:ap.expected_records};
 const rp=put(ap.result_path,ap.expected_result);
 return{records:ap.expected_records,result:ap.expected_result,inventory:{objects:ap.retained.map(r=>({...r,retained:true,fully_emitted:true})),copy_result:rp,complete:true}};
}

function buildGuard29SyntheticFixture(planTemplate,H,options={}){
 const clone=v=>JSON.parse(JSON.stringify(v)),P=clone(planTemplate),{utf8,bytesPin,textPin,canonical,equal}=H;
 P.status="EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE";
 P.frozen=P.frozen||{controller:textPin("SYNTHETIC_CONTROLLER"),authority:textPin("SYNTHETIC_AUTHORITY"),workflow:textPin("SYNTHETIC_WORKFLOW")};
 const M=new Map(),C=new Map(),readLog=[],sourceTargets=[];
 const put=(path,value)=>{const b=value instanceof Uint8Array?value:typeof value==="string"?utf8(value):utf8(JSON.stringify(value,null,2)+"\n");M.set(path,b);const p=bytesPin(b);C.set(path,p);return p;};
 const dig=v=>{const p=textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 const st=p=>({bytes:p.bytes,sha256:p.sha256});
 const audit=(names,axioms=[])=>names.map(n=>"'"+n+"' depends on axioms: ["+axioms.join(", ")+"]\n").join("");
 const makeBlob=(n,seed)=>Uint8Array.from({length:n},(_,i)=>(seed+i*17)%251);
 const origin={run_id:900023,job_id:900024,activation_commit:"a".repeat(40),stage_commit:"b".repeat(40),attempt:1,original_job_completed:true,root_custody_record:textPin("SYNTHETIC_ROOT_CUSTODY\n"),original_inventory:textPin("SYNTHETIC_COMPLETE_INVENTORY\n"),root_authenticated_original_custody:true,complete_output_inventory:true,original_run_reexecutions:0,original_endpoint_reacquisitions:0,original_decoded_log_acquired:true};
 const restored=[],ready=new Set();
 for(const p of P.providers){
  const r={module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:p.original_qualification_locator,original_qualification_digest:p.original_qualification_digest,original_qualification_scope_unchanged:true,retained_carrier:p.catalogue_row,new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0};
  if(!equal(dig(r),p.expected_restore_record_digest))throw Error("Synthetic restore projection differs from immutable plan "+p.module);
  put(p.restore_receipt_path,r);C.set(p.transport.retained_path,p.transport.payload);restored.push(r);ready.add(p.module);
 }
 const catalogue={...P.prior_catalogue_metadata,rows:P.providers.map(p=>p.catalogue_row)};
 P.prior_carrier_catalog=put("prior_object_carriers/CARRIER_CATALOG.json",catalogue);
 put("RESTORED_GUARD23_SUBSET.json",{schema:"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1",descriptor:P.prior_descriptor,catalogue:P.prior_carrier_catalog,rows:restored,original_qualification_scope_unchanged:true,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0});
 const expected=P.providers.map(p=>({path:p.transport.retained_path,pin:p.transport.payload})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const inventory={schema:P.omission_inventory_schema,task:P.task,run_id:origin.run_id,head:origin.activation_commit,scope:"PRIOR38_PROVIDER_PAYLOADS_ONLY",catalogue:{path:"prior_object_carriers/CARRIER_CATALOG.json",pin:P.prior_carrier_catalog},configured:true,complete:true,expected,retained_and_omitted:expected,missing:[],expected_count:38,omitted_count:38,omitted_payload_bytes:20377817,artifact_retention:true,new_source_type_object_payloads_omitted:0,new_external_archive_acquisitions:0,first_carrier_objects:0,source_or_provider_or_type_execution:0};
 const added=addGuard26SyntheticSavedObject(P,H,put,restored);
 inventory.adopted_guard25_saved_object=added.inventory;
 put(P.omission_inventory_path,inventory);
 restored.push(added.record);ready.add(P.adopted_guard25.provider.module);
 const added26=addGuard27SyntheticSavedObject(P,H,put,restored);
 inventory.adopted_guard26_saved_object=added26.inventory;
 put(P.omission_inventory_path,inventory);
 restored.push(added26.record);ready.add(P.adopted_guard26.provider.module);
 const added27=addGuard28SyntheticSavedObject(P,H,put,restored);
 inventory.adopted_guard27_saved_object=added27.inventory;
 put(P.omission_inventory_path,inventory);
 restored.push(added27.record);ready.add(P.adopted_guard27.provider.module);
 const added28=addGuard29SyntheticSavedObject(P,H,put,restored);
 inventory.adopted_guard28_saved_object=added28.inventory;
 restored.push(added28.record);ready.add(P.adopted_guard28.provider.module);
 const affine=addAffineSyntheticObjects(P,H,put);
 inventory.separately_restored_affine_objects=affine.inventory;
 for(const r of affine.records){restored.push(r);ready.add(r.module);}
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
  const lean="/synthetic/native311-runtime-"+origin.run_id+"/lean-4.19.0-linux/bin/lean",out="/synthetic/p196-original-guard29-"+origin.run_id;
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
   if(typeStatus==="PASS"){ar.printed_axioms=t.driver.audits.map(declaration=>({declaration,axioms:[]}));put(t.type_folder+"/Audit.olean",makeBlob(128+t.index,80+t.index));q.usable_fresh_object=true;ready.add(t.module);fresh.push({module:t.module,fresh:{object:sr.candidate_object,source:t.source,index:t.index,origin:"ORIGINAL_GUARD29_SOURCE_BUILD"}});}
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
 const allRestored=[...restored],native=allRestored.filter(x=>x.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS"),external=allRestored.filter(x=>x.kind==="ROOT361_ORIGINAL_NAMED_AUDITS");
 const common={guard23_snapshot:P.guard23_snapshot,guard24_consumption_snapshot:P.guard24_consumption_snapshot,guard25_consumption_snapshot:P.guard25_consumption_snapshot,adopted_guard25_descriptor:P.adopted_guard25.descriptor,adopted_guard25_restore_result:added.result,guard26_consumption_snapshot:P.guard26_consumption_snapshot,adopted_guard26_descriptor:P.adopted_guard26.descriptor,adopted_guard26_restore_result:added26.result,guard27_consumption_snapshot:P.guard27_consumption_snapshot,adopted_guard27_descriptor:P.adopted_guard27.descriptor,adopted_guard27_restore_result:added27.result,guard28_consumption_snapshot:P.guard28_consumption_snapshot,adopted_guard28_descriptor:P.adopted_guard28.descriptor,adopted_guard28_restore_result:added28.result,saved_affine_snapshot:P.saved_affine_snapshot,saved_affine_descriptor:P.saved_affine.descriptor,saved_affine_restore_result:affine.result,separately_restored_affine_objects:5,affine_new_mathematical_or_full_type_credit:0,prior_descriptor:P.prior_descriptor,saved_git_objects_copied:47,root361_saved_objects_copied:25,first_carrier_objects_copied:0,new_external_archive_acquisitions:0,root361_new_full_public_type_audits:0,restored_provider_compiler_invocations:0,prior_passed_type_audit_reexecutions:0,global_prior_qualification_scope_unchanged:true,outside_required_cone_qualification:P.global_qualification_policy,historical_registry_or_ledger_writes:0,old_original_endpoint_requests:0,old_archive_downloads:0,quarantined_original_objects_copied:0,quarantined_original_proof_recompilations:0};
 put("BATCH_RECEIPT.json",{schema:"P196_ORIGINAL_GUARD29_COMPLETE_BATCH_V1",...common,task:P.task,selection:P.selection,manifest:P.manifest,run_id:origin.run_id,head:origin.activation_commit,attempt:1,results,uninvoked,restored_original_cache:allRestored,saved_git_restored_original_cache:restored,first_carrier_import_original_cache:[],dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:results.length,source_compiler_invocations:results.length,imported_type_audit_compiler_invocations:typed.length,imported_type_audit_results:typed,prior_fresh_objects_copied:native.length,root361_objects_copied:external.length,root361_restored_original_cache:external,quarantined_imported_type_audit_compiler_invocations:0,automatic_retry_allowed:false,separate_official_object_checker:false});
 put("FRESH_CACHE_MANIFEST.json",{schema:"P196_ORIGINAL_GUARD29_FRESH_CACHE_V1",...common,native_restored_rows:native,root361_restored_rows:external,restored_rows:allRestored,saved_git_restored_rows:restored,first_carrier_import_rows:[],prior_ready_object_count:47,copied_dependency_count:47,native_objects_copied:22,root361_objects_copied:25,required_prior_object_bytes:34252224,dependency_compiler_invocations:0,rows:[],verified_new_guard_objects:fresh});
 const input={schema:"P196_GUARD29_ORIGINAL_RESULT_INPUT_V1",custody_mode:"ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED",origin,members:[],omission_markers:expected.map(r=>({...r,artifact_bytes_retained:true,catalogue:P.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"}))};
 const refresh=()=>{input.members=Array.from(C,([path,pin])=>({path,pin}));return input;};
 const readMember=async(path,size)=>{readLog.push(path);if(!M.has(path))throw Error("No synthetic byte payload "+path);return M.get(path);};
 return{plan:P,planRaw:JSON.stringify(P,null,2)+"\n",input:refresh(),readMember,readLog,members:M,catalogue:C,put,refresh,json:path=>JSON.parse(H.decodeUtf8Strict(M.get(path))),del:path=>{M.delete(path);C.delete(path);},qualification:"SYNTHETIC_ONLY: fabricated bytes and plan pins; no actual outcome, Lean code, archive parser, provider or endpoint executed."};
}

