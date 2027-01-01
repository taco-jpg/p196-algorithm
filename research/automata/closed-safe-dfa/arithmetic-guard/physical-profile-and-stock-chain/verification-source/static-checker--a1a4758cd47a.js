function checkGuard27Observer(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),dig=x=>{const p=H.textPin(H.canonical(x));return{sha256:p.sha256,bytes:p.bytes};};
 const P=I.plan,Q=I.parent_plan,M=I.manifest,D=I.descriptor,A=P.adopted_guard26;
 eq("Exact current source bytes",H.textPin(I.source),pin(I.source_pin));
 eq("Exact current plan bytes",H.textPin(I.plan_raw),pin(I.plan_pin));
 eq("Exact current plan serialization",I.plan_raw,JSON.stringify(P,null,2)+"\n");
 eq("Exact parent source identity",H.textPin(I.parent_source),I.inverse.parent);
 eq("Complete inverse before text",I.inverse.before_utf8,I.parent_source);eq("Complete inverse after text",I.inverse.after_utf8,I.source);
 let s=I.parent_source;for(const e of I.inverse.operations){eq("Forward region "+e.index,s.slice(e.offset_utf16,e.offset_utf16+e.before.length),e.before);s=s.slice(0,e.offset_utf16)+e.after+s.slice(e.offset_utf16+e.before.length);}
 eq("Whole forward reconstruction",s,I.source);
 for(const e of [...I.inverse.operations].reverse()){eq("Reverse region "+e.index,s.slice(e.offset_utf16,e.offset_utf16+e.after.length),e.after);s=s.slice(0,e.offset_utf16)+e.before+s.slice(e.offset_utf16+e.after.length);}
 eq("Whole reverse reconstruction",s,I.parent_source);eq("Exactly declared regions",I.inverse.operations.length,21);
 eq("Current fixed frozen triple",P.frozen,I.frozen);
 eq("Current manifest",P.manifest,I.manifest_pin);eq("Current selection",P.selection,I.selection_pin);eq("Current corrected interface",P.interface,I.interface_pin);
 eq("Current task",P.task,M.task);eq("Current checkpoint root",P.checkpoint_root,M.checkpoint_root);
 eq("Expected source hard-binds plan",I.source.match(/ const pp=(.+);/)[1],JSON.stringify(pin(I.plan_pin)));
 for(const k of ["providers","adopted_guard25","prior_descriptor","restoration_helper","limits","runtime","prior_carrier_catalog","prior_catalogue_metadata","foundation_carrier","foundation_relation","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","normalize_saved_qualification","prior_authority_inputs","official_sdk_modules","zero_replay_policy"])eq("Preserved plan "+k,P[k],Q[k]);
 eq("Current counts",P.counts,M.counts);eq("Seven fresh targets",P.targets.length,7);
 let bytes=0,driverBytes=0,types=0,audits=0;
 for(let i=0;i<P.targets.length;i++){
  const t=P.targets[i],m=M.build_order[i];
  for(const k of ["index","module","source","relative_source","role","imports","evidence_kind","literal_ordered_audits"])eq("Target"+i+" "+k,t[k],m[k]);
  eq("Target"+i+" full manifest digest",t.whole_target_digest,dig(m));
  eq("Target"+i+" exact driver",t.driver,m.public_type_audit);
  eq("Target"+i+" ordered audits",t.ordered_audits,m.audits);
  eq("Target"+i+" exact API",t.source_api,m.author_api);
  eq("Target"+i+" closed source peer",t.closed_source_peer,m.independent_peer);
  eq("Target"+i+" source evidence path",t.source_path,"source_"+i+"/SOURCE.lean.txt");
  eq("Target"+i+" object evidence path",t.source_object_path,"source_"+i+"/"+t.module.split(".").at(-1)+".olean");
  eq("Target"+i+" type evidence folder",t.type_folder,"source_"+i+"_public_types");
  bytes+=t.source.bytes;driverBytes+=t.driver.source.bytes;types+=t.driver.public_type_count;audits+=t.ordered_audits.length;
 }
 eq("Source bytes",bytes,108207);eq("Driver bytes",driverBytes,39235);eq("Imported types",types,91);eq("Ordered audits",audits,44);
 eq("Forty original objects",P.counts.restored_qualified_objects,40);eq("Native15",P.counts.native_qualified_objects,15);eq("External25",P.counts.external_original_objects,25);
 eq("Exact object byte sum",P.providers.reduce((n,r)=>n+r.object.bytes,0)+P.adopted_guard25.provider.object.bytes+A.provider.object.bytes,31143904);
 eq("Omitted38 only",P.omission_contract.allowed_payloads,38);eq("Unchanged omission bytes",P.omission_contract.payload_bytes,20377817);eq("Two fully emitted object bytes",P.omission_contract.additional_saved_object_bytes,1466464);
 eq("Current26 separate consumption",P.guard26_consumption_snapshot,M.guard26_consumption_snapshot);
 eq("New exact descriptor",A.descriptor,M.adopted_guard26_descriptor);eq("New exact helper",A.helper,M.adopted_guard26_helper);
 eq("New complete provider",A.provider,D.provider);eq("New retained identity",A.retained,M.adopted_guard26_retention);
 eq("New descriptor bytes",H.textPin(I.descriptor_raw),A.descriptor);
 eq("New native index",A.provider.index,39);eq("New native original type scope",A.original_public_types,8);eq("New native original audit scope",A.original_ordered_audits,3);eq("No new inherited credit",A.new_type_or_audit_credit,0);
 const R=A.expected_restore_record;
 for(const k of ["index","module","source","object","imports","kind"])eq("New copied record "+k,R[k],D.provider[k]);
 eq("New copied original driver",R.original_driver,D.provider.driver);
 eq("New copied original qualification",R.original_qualification_digest,D.provider.qualification.whole_row_digest);
 eq("New copied original locator",R.original_qualification_locator,{document:D.provider.qualification.document,path:D.provider.qualification.path});
 eq("New copied exact receipt",R.original_qualified_receipt,D.provider.evidence.qualified_receipt);
 eq("New copied retained bytes",R.retained_and_fully_emitted,M.adopted_guard26_retention);
 eq("New copied record observer digest",A.expected_restore_record_digest,dig(R));
 eq("New copied ordered audits",R.original_ordered_audits,D.provider.ordered_audits);
 eq("New result whole counts",A.expected_result.counts,D.counts);eq("New result sole row",A.expected_result.copies,[R]);
 eq("New result exact descriptor",A.expected_result.descriptor,A.descriptor);eq("New result exact original adoption",A.expected_result.original_adoption,D.authorities.adoption);
 eq("New result exact full retention",A.expected_result.retained_and_fully_emitted,[A.retained]);
 eq("New schema",A.expected_result.schema,"P196_GUARD27_ADOPTED_GUARD26_COPY_RESULT_V1");
 for(const k of ["new_full_public_type_credit","source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","new_external_archive_acquisitions","original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"])eq("New copy zero "+k,R[k],0);
 eq("New receipt path",A.restore_receipt_path,"restored_39/RESTORE_RECEIPT.json");
 eq("New result path",A.result_path,"RESTORED_ADOPTED_GUARD26.json");
 for(const [k,r]of Object.entries(A.authorities)){eq("New authority "+k,r.pin,D.authorities[k]);eq("New authority path "+k,r.path,"adopted_guard26_evidence/"+k.toUpperCase()+".json");}
 for(const [k,r]of Object.entries(A.evidence)){eq("New evidence "+k,r.pin,D.provider.evidence[k]);eq("New evidence path "+k,r.path,"adopted_guard26_evidence/"+k+".original");}
 eq("New whole actual26 admission digest",H.textPin(H.canonical(I.original26_adoption.source_and_type_admissions[0])+"\n"),D.provider.qualification.whole_row_digest);
 eq("New actual26 unique admission",I.original26_adoption.source_and_type_admissions.length,1);
 eq("New actual26 original status",I.original26_adoption.status,"COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED");
 eq("New actual26 qualified row",I.original26_qualified,I.original26_batch.results[0]);
 eq("New actual26 source PASS",I.original26_qualified.original.status,"PASS");
 eq("New actual26 types PASS",I.original26_qualified.imported_type_audit.status,"PASS");
 eq("New actual26 exact type count",I.original26_qualified.imported_type_audit.public_type_count,8);
 eq("New actual26 source",I.original26_qualified.source,A.provider.source);
 eq("New actual26 exact object",I.original26_qualified.original.candidate_object,A.provider.object);
 eq("New actual26 prior count",I.original26_batch.restored_original_cache.length,39);
 eq("New actual26 cached prior rows",I.original26_cache.restored_rows,I.original26_batch.restored_original_cache);
 function span(s,l,r){const a=s.indexOf(l),b=s.indexOf(r,a);if(a<0||b<a)throw Error("Missing extent "+l);return s.slice(a,b);}
 eq("Literal hash/UTF8 helpers",I.source.slice(0,I.source.indexOf("async function")),I.parent_source.slice(0,I.parent_source.indexOf("async function")));
 eq("Literal saved38 restoration/omission reader",span(I.source," const expectedCatalogue="," const ap=P.adopted_guard25"),span(I.parent_source," const expectedCatalogue="," const ap=P.adopted_guard25"));
 eq("Literal admitted25 complete reader",span(I.source," const ap=P.adopted_guard25","\n let addedResult26=null;"),span(I.parent_source," const ap=P.adopted_guard25","\n const savedRestored"));
 eq("Literal source/type/disposition reader",span(I.source," const failure=await json(",' ok("Batch exact origin/control identities"').replaceAll("/p196-original-guard27-","/p196-original-guard26-").replaceAll("ORIGINAL_GUARD27_SOURCE_BUILD","ORIGINAL_GUARD26_SOURCE_BUILD"),span(I.parent_source," const failure=await json(",' ok("Batch exact origin/control identities"'));
 for(const t of ["guard26_consumption_snapshot","adopted_guard26_descriptor","adopted_guard26_restore_result"])ok("Current main exposes "+t,I.main.includes('"'+t+'"'));
 for(const t of ["P196_GUARD27_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1","adopted_guard26_saved_object","P196_GUARD27_ADOPTED_GUARD26_COPY_RESULT_V1"])ok("Current finalizer exposes "+t,I.finalizer.includes(t));
 ok("Original25 schema remains historical",I.finalizer.includes("P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1"));
 eq("Current schema observer pin",pin(I.schema.observer),pin(I.source_pin));eq("Current schema expected-plan pin",pin(I.schema.expected_plan),pin(I.plan_pin));
 eq("Current schema fresh exact counts",I.schema.fixed_scope.fresh,{sources:7,types:91,ordered_source_audits:44,source_bytes:108207,driver_bytes:39235});
 eq("Current schema total prior exact counts",I.schema.fixed_scope.total_prior,{objects:40,native:15,external:25,object_bytes:31143904,payload_bytes:21844281});
 return{schema:"P196_GUARD27_OBSERVER_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,execution:{actual27_evidence:0,native:0,endpoints:0,refs:0}};
}

