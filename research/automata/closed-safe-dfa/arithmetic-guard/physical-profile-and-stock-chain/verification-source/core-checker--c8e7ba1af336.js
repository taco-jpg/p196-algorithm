function checkGuard26ObserverCore(I,H){
 const checks=[];const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});
 const ok=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const P=JSON.parse(I.plan.raw),O=JSON.parse(I.parentPlan.raw),V=JSON.parse(I.inverse.raw);
 const M=JSON.parse(I.manifest.raw),S=JSON.parse(I.selection.raw),D=JSON.parse(I.descriptor.raw),A=P.adopted_guard25;
 for(const [k,v]of Object.entries(I))if(v&&typeof v.raw==="string"&&v.pin)eq("Whole input identity "+k,H.textPin(v.raw),pin(v.pin));
 eq("Inverse previous exact whole source",V.previous.text,I.parent.raw);
 eq("Inverse current exact whole source",V.current.text,I.source.raw);
 eq("Inverse previous identity",pin(V.previous),pin(I.parent.pin));
 eq("Inverse current identity",pin(V.current),pin(I.source.pin));
 eq("Exactly twenty sequential text regions",V.operations.length,20);
 let f=V.previous.text;
 for(let n=0;n<V.operations.length;n++){const r=V.operations[n];eq("Forward region "+n,f.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}
 eq("Whole forward reconstruction",f,I.source.raw);
 for(let n=V.operations.length-1;n>=0;n--){const r=V.operations[n];eq("Reverse region "+n,f.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);f=f.slice(0,r.offset_utf16)+r.before+f.slice(r.offset_utf16+r.after.length);}
 eq("Whole inverse reconstruction",f,I.parent.raw);
 const exportMarker="async function observeOriginalGuard";
 eq("All hash, UTF8, pin and byte primitives literal",I.source.raw.slice(0,I.source.raw.indexOf(exportMarker)),I.parent.raw.slice(0,I.parent.raw.indexOf(exportMarker)));
 const span=(s,a,b)=>{const n=s.indexOf(a),e=s.indexOf(b,n);if(n<0||e<0)throw Error("Missing reviewed extent "+a);return s.slice(n,e);};
 const loopA=" for(const t of P.targets){",loopB='\n ok("Batch exact origin/control identities"';
 const norm=s=>s.replaceAll("/p196-original-guard26-","/p196-original-guard25-").replaceAll("ORIGINAL_GUARD26_SOURCE_BUILD","ORIGINAL_GUARD25_SOURCE_BUILD");
 eq("Entire source/type/disposition and incomplete-evidence loop literal",norm(span(I.source.raw,loopA,loopB)),span(I.parent.raw,loopA,loopB));
 eq("Complete old38 catalogue/restoration/omission loop literal",span(I.source.raw," const expectedCatalogue=","\n const ap=P.adopted_guard25"),span(I.parent.raw," const expectedCatalogue=","\n const savedRestored="));
 const readerA=" async function bytes(",readerB="\n\n\n\n const expectedCatalogue=";
 eq("All actual byte JSON stream audit readers literal",span(I.source.raw,readerA,readerB),span(I.parent.raw,readerA,readerB));
 eq("Immutable current plan literal",JSON.parse(span(I.source.raw," const pp=",";\n if(!equal").slice(" const pp=".length)),pin(I.plan.pin));
 eq("Plan frozen controller",P.frozen.controller,pin(I.frozenController.pin));
 eq("Plan frozen authority",P.frozen.authority,pin(I.frozenAuthority.pin));
 eq("Plan frozen workflow",P.frozen.workflow,pin(I.frozenWorkflow.pin));
 eq("Plan manifest",P.manifest,pin(I.manifest.pin));eq("Plan selection",P.selection,pin(I.selection.pin));eq("Plan interface",P.interface,pin(I.interface.pin));
 eq("Plan parent observer",P.parent_observer,pin(I.parent.pin));eq("Plan parent plan",P.parent_plan,pin(I.parentPlan.pin));
 eq("Plan current task",P.task,M.task);eq("Plan result-only status",P.status,"EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE");
 for(const k of ["counts","limits","runtime","workflow_path","checkpoint_root","activation_path","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","prior_descriptor","restoration_helper","global_qualification_policy"])eq("Plan manifest projection "+k,P[k],M[k]);
 eq("Selection exact build order",S.build_order,M.build_order);
 eq("Plan old38 provider rows literal",P.providers,O.providers);
 for(const k of ["prior_carrier_catalog","prior_catalogue_metadata","foundation_carrier","foundation_relation","zero_replay_policy","normalize_saved_qualification","official_sdk_modules"])eq("Historical saved38 invariant "+k,P[k],O[k]);
 eq("Old38 output path remains literal",P.restoration_output.path,O.restoration_output.path);
 eq("Old38 output schema remains literal",P.restoration_output.schema,O.restoration_output.schema);
 eq("Old38 omission count",P.omission_contract.allowed_payloads,38);
 eq("Old38 omission bytes",P.omission_contract.payload_bytes,20377817);
 eq("Current omission inventory schema",P.omission_inventory_schema,"P196_GUARD26_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1");
 eq("Prior external named-audit scope literal",P.prior_scope.external_original_named_audits_contract,O.prior_scope.external_original_named_audits_contract);
 eq("No new external full-type credit",P.prior_scope.new_external_full_type_credit,0);
 eq("Six source rows only",P.targets.length,6);
 const priorModules=new Set(P.providers.map(x=>x.module));priorModules.add(A.provider.module);
 for(let n=0;n<P.targets.length;n++){
  const t=P.targets[n],m=M.build_order[n];
  eq("Target "+n+" index",t.index,n);eq("Target "+n+" module",t.module,m.module);
  for(const k of ["source","relative_source","imports","role","evidence_kind","literal_ordered_audits"])eq("Target "+n+" "+k,t[k],m[k]);
  eq("Target "+n+" emitted audit order",t.ordered_audits,m.audits);
  eq("Target "+n+" exact driver contract",t.driver,m.public_type_audit);
  eq("Target "+n+" original consumption digest",t.whole_target_digest,((q)=>({sha256:q.sha256,bytes:q.bytes}))(H.textPin(H.canonical(m))));
  eq("Target "+n+" source path",t.source_path,"source_"+n+"/SOURCE.lean.txt");
  eq("Target "+n+" source object path",t.source_object_path,"source_"+n+"/"+m.module.split(".").pop()+".olean");
  eq("Target "+n+" type folder",t.type_folder,"source_"+n+"_public_types");
  eq("Target "+n+" source API",t.source_api,m.author_api);
  eq("Target "+n+" distinct peer",t.closed_source_peer,m.independent_peer);
  ok("Target "+n+" imports available in exact order",t.imports.every(x=>P.official_sdk_modules.includes(x)||priorModules.has(x)));
  priorModules.add(t.module);
 }
 eq("Fresh selected source bytes",P.targets.reduce((a,t)=>a+t.source.bytes,0),76964);
 eq("Fresh imported driver bytes",P.targets.reduce((a,t)=>a+t.driver.source.bytes,0),28990);
 eq("Fresh public type count",P.targets.reduce((a,t)=>a+t.driver.public_type_count,0),78);
 eq("Fresh ordered audit count",P.targets.reduce((a,t)=>a+t.ordered_audits.length,0),31);
 ok("Prior accepted RunPairing never selected",!P.targets.some(t=>t.module===A.provider.module||t.source.git_blob===A.provider.source.git_blob));
 eq("Original25 snapshot exact descriptor authorities",P.guard25_consumption_snapshot,D.authorities);
 eq("Added descriptor exact manifest pin",A.descriptor,M.adopted_guard25_descriptor);
 eq("Added descriptor whole bytes",A.descriptor,pin(I.descriptor.pin));
 eq("Added helper exact manifest pin",A.helper,M.adopted_guard25_helper);eq("Added helper whole bytes",A.helper,pin(I.helper.pin));
 eq("Added provider exact descriptor",A.provider,D.provider);
 eq("Added retained identity exact manifest",A.retained,M.adopted_guard25_retention);
 eq("Added retained object exact source-qualified object",A.retained.pin,D.provider.object);
 eq("Added retained path exact provider",A.retained.path,D.provider.retained_path);
 eq("Added object immutable byte count",A.retained.pin.bytes,933704);
 eq("Added original public types",A.original_public_types,10);
 eq("Added original ordered audits",A.original_ordered_audits,6);
 eq("Added type/audit credit zero",A.new_type_or_audit_credit,0);
 eq("Added object never omitted",P.omission_contract.additional_saved_object_omission_allowed,false);
 eq("Added object full bytes required",P.omission_contract.additional_saved_object_payload_required,true);
 eq("Added object required byte count",P.omission_contract.additional_saved_object_bytes,A.retained.pin.bytes);
 const r={index:38,module:D.provider.module,source:D.provider.source,object:D.provider.object,imports:D.provider.imports,kind:D.provider.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:{document:D.provider.qualification.document,path:D.provider.qualification.path},original_qualification_digest:D.provider.qualification.whole_row_digest,original_qualification_scope_unchanged:true,original_public_types:10,original_ordered_audits:D.provider.ordered_audits,original_driver:D.provider.driver,original_qualified_receipt:D.provider.evidence.qualified_receipt,retained_and_fully_emitted:M.adopted_guard25_retention,new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0};
 eq("Complete reconstructed copy record",A.expected_restore_record,r);
 const rd=H.textPin(H.canonical(r));eq("Exact copy record digest",A.expected_restore_record_digest,{sha256:rd.sha256,bytes:rd.bytes});
 eq("Complete reconstructed copy result",A.expected_result,{schema:"P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",descriptor:M.adopted_guard25_descriptor,original_adoption:D.authorities.adoption,copies:[r],retained_and_fully_emitted:[M.adopted_guard25_retention],counts:D.counts,original_qualification_scope_unchanged:true,new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0});
 for(const [name,w]of Object.entries(A.authorities)){eq("Added authority pin "+name,w.pin,D.authorities[name]);eq("Added authority physical path "+name,w.path,"adopted_guard25_evidence/"+name.toUpperCase()+".json");}
 eq("Six original authority documents",Object.keys(A.authorities).sort(),["adoption","batch","cache","custody","inventory","runtime"]);
 for(const [name,w]of Object.entries(A.evidence)){eq("Added original evidence pin "+name,w.pin,D.provider.evidence[name]);eq("Added original evidence path "+name,w.path,"adopted_guard25_evidence/"+name+".original");}
 eq("Ten original evidence members",Object.keys(A.evidence).length,10);
 eq("Added descriptor path",A.descriptor_path,"adopted_guard25_evidence/DESCRIPTOR.json");
 eq("Added source path",A.source_path,"adopted_guard25_evidence/SOURCE.lean.txt");
 eq("Added driver path",A.driver_path,"adopted_guard25_evidence/AUDIT.lean.txt");
 eq("Added record path",A.restore_receipt_path,"restored_38/RESTORE_RECEIPT.json");
 eq("Added result path",A.result_path,"RESTORED_ADOPTED_GUARD25.json");
 for(const [name,p]of Object.entries(D.authorities))eq("Prior authority catalogue added "+name,P.prior_authority_inputs["guard25_"+name],p);
 for(const [name,p]of Object.entries(O.prior_authority_inputs))eq("Prior authority catalogue retained "+name,P.prior_authority_inputs[name],p);
 ok("Added object no old omission path",!P.providers.some(p=>p.transport.retained_path===A.retained.path));
 eq("Native39 total object bytes",P.providers.reduce((s,p)=>s+p.object.bytes,0)+A.provider.object.bytes,M.counts.restored_object_bytes);
 eq("Saved39 total payload bytes",P.providers.reduce((s,p)=>s+p.transport.payload.bytes,0)+A.provider.object.bytes,M.counts.saved_git_payload_bytes);
 ok("Full actual byte read precedes readiness",I.source.raw.indexOf("const addedObject=await bytes(ap.retained.path,ap.retained.pin);")<I.source.raw.indexOf("ready.add(ap.provider.module)"));
 ok("Readiness gated by entire added block",I.source.raw.includes("if(addedObject!==null&&findings.length===additionalBefore)ready.add(ap.provider.module);"));
 for(const literal of [
  'oldQualified?.status==="PASS"&&oldQualified?.usable_fresh_object===true',
  'oldSource?.status==="PASS"&&oldSource?.exit_code===0',
  'oldType?.status==="PASS"&&oldType?.exit_code===0&&oldType?.public_type_count===10',
  'oldQualified?.original,oldSource','oldQualified?.imported_type_audit,oldType',
  'oldSource?.candidate_object,ap.provider.object',
  'oldDocs.batch?.restored_original_cache,restored','oldDocs.cache?.restored_rows,restored',
  'copy_result:verified.get(ap.result_path),complete:true',
  '!priorWitnesses.has(ap.retained.path)&&!expectedPrior.some(r=>r.path===ap.retained.path)',
  'record.guard25_consumption_snapshot,P.guard25_consumption_snapshot',
  'record.adopted_guard25_descriptor,P.adopted_guard25.descriptor',
  'record.adopted_guard25_restore_result,addedResult'
 ])ok("Required actual evidence predicate "+literal,I.source.raw.includes(literal));
 for(const literal of [
  'result["schema"]=="P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1"',
  '"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"',
  '"adopted_guard25_saved_object":adopted',
  'retained_new and emitted_new and result_pin is not None'
 ])ok("Exact current finalizer predicate "+literal,I.finalizer.raw.includes(literal));
 return {schema:"P196_GUARD26_OBSERVER_DISTINCT_CORE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{observer:0,controller:0,source:0,provider:0,type:0,endpoint:0,ref:0}};
}
