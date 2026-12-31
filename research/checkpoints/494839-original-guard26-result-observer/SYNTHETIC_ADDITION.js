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
