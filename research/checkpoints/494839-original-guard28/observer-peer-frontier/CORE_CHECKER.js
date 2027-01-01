function reviewObserver28Core(I,H){
 const checks=[],eq=(name,a,b)=>{checks.push({name,pass:H.equal(a,b)});},ok=(name,p)=>{checks.push({name,pass:!!p});};
 const pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const parse=k=>JSON.parse(I[k].raw);
 const S=I.source.raw,O=I.parent_source.raw,P=parse("plan"),Q=parse("parent_plan"),V=parse("inverse"),M=parse("manifest"),L=parse("selection"),D=parse("descriptor"),T=parse("types"),C=parse("schema"),A=parse("adoption27");
 for(const[k,w]of Object.entries(I))eq("Exact input bytes "+k,H.textPin(w.raw),pin(w.pin));
 eq("Whole before text",V.before_utf8,O);eq("Whole after text",V.after_utf8,S);
 eq("Parent source identity",V.parent,pin(I.parent_source.pin));eq("Current source identity",V.current,pin(I.source.pin));
 eq("Exact region count",V.operations.length,21);
 let f=O;
 for(const[o,r]of V.operations.entries()){eq("Forward region "+o,f.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}
 eq("Complete forward bytes",f,S);
 let b=S;
 for(let i=V.operations.length-1;i>=0;i--){const r=V.operations[i];eq("Reverse region "+i,b.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);b=b.slice(0,r.offset_utf16)+r.before+b.slice(r.offset_utf16+r.after.length);}
 eq("Complete reverse bytes",b,O);
 const extent=(s,a,z)=>{const x=s.indexOf(a),y=s.indexOf(z,x);if(x<0||y<0)throw Error("Missing extent "+a+" / "+z);return s.slice(x,y);};
 eq("All hash UTF8 equality readers literal",S.slice(0,S.indexOf("async function observeOriginalGuard28")),O.slice(0,O.indexOf("async function observeOriginalGuard27")));
 eq("All old38 and original25/26 admission readers literal",
  extent(S," const expectedCatalogue="," let addedResult27=null;"),
  extent(O," const expectedCatalogue="," const savedRestored="));
 eq("Whole fresh source/type/disposition loop literal except current path/origin",
  extent(S,' const failure=await json("CONTROLLER_FAILURE.json"',' if(!complete){'),
  extent(O,' const failure=await json("CONTROLLER_FAILURE.json"',' if(!complete){')
   .replaceAll("/p196-original-guard27-","/p196-original-guard28-").replaceAll("ORIGINAL_GUARD27_SOURCE_BUILD","ORIGINAL_GUARD28_SOURCE_BUILD"));
 eq("Whole incomplete-evidence handling literal",
  extent(S," if(!complete){",' ok("Batch exact origin/control identities"'),
  extent(O," if(!complete){",' ok("Batch exact origin/control identities"'));
 const embedded=JSON.parse(S.match(/const pp=(\{[^\n]+\});/)[1]);eq("Production observer binds whole exact plan",embedded,pin(I.plan.pin));
 eq("Plan parent observer",P.parent_observer,pin(I.parent_source.pin));eq("Plan parent plan",P.parent_plan,pin(I.parent_plan.pin));
 eq("Parent observer distinct peer status",parse("parent_peer").status,"CLOSED_UNCHANGED");
 eq("Plan task",P.task,M.task);eq("Plan task selection",P.task,L.task);
 eq("Plan exact counts",P.counts,M.counts);eq("Selection exact counts",P.counts,L.counts);
 for(const k of ["limits","runtime","prior_descriptor","restoration_helper","checkpoint_root","workflow_path","activation_path","global_qualification_policy","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot"])eq("Plan/current manifest "+k,P[k],M[k]);
 for(const k of ["controller","authority","workflow"])eq("Frozen "+k,P.frozen[k],pin(I["frozen_"+k].pin));
 eq("Manifest pin",P.manifest,pin(I.manifest.pin));eq("Selection pin",P.selection,pin(I.selection.pin));eq("Interface pin",P.interface,pin(I.interface.pin));
 const changed=new Set(["schema","task","checkpoint_root","workflow_path","activation_path","frozen","manifest","selection","interface","parent_observer","parent_plan","counts","targets","omission_inventory_schema","omission_contract","prior_scope","global_qualification_policy","qualification","restoration_output","guard27_consumption_snapshot","adopted_guard27"]);
 for(const k of Object.keys(Q))if(!changed.has(k))eq("Inherited plan field unchanged "+k,P[k],Q[k]);
 eq("Same exact base38 provider count",P.providers.length,38);
 for(let i=0;i<38;i++){eq("Original provider whole row "+i,P.providers[i],Q.providers[i]);eq("Original provider scope "+i,P.providers[i].expected_restore_record_digest,Q.providers[i].expected_restore_record_digest);eq("Original retained carrier "+i,P.providers[i].transport,Q.providers[i].transport);}
 eq("Prior catalogue unchanged",P.prior_carrier_catalog,Q.prior_carrier_catalog);
 eq("Prior Foundation identity unchanged",P.foundation_relation,Q.foundation_relation);
 eq("Existing25 evidence reader plan unchanged",P.adopted_guard25,Q.adopted_guard25);eq("Existing26 evidence reader plan unchanged",P.adopted_guard26,Q.adopted_guard26);
 eq("Six exact source targets",P.targets.length,6);eq("Manifest six exact source targets",M.build_order.length,6);
 for(let i=0;i<6;i++){
  const t=P.targets[i],m=M.build_order[i],l=L.build_order[i],ty=T.modules[i];
  eq("Target "+i+" whole manifest/selection",m,l);
  for(const k of ["index","module","source","relative_source","role","imports","evidence_kind","literal_ordered_audits"])eq("Target "+i+" "+k,t[k],m[k]);
  eq("Target "+i+" qualified audits",t.ordered_audits,m.audits);eq("Target "+i+" full driver contract",t.driver,m.public_type_audit);
  eq("Target "+i+" imported map",t.driver,M.public_type_audits_by_module[t.module]);
  eq("Target "+i+" exact source API",t.source_api,m.author_api);eq("Target "+i+" exact source peer",t.closed_source_peer,m.independent_peer);
  const md=H.textPin(H.canonical(m));eq("Target "+i+" canonical consumed digest",t.whole_target_digest,{bytes:md.bytes,sha256:md.sha256});
  eq("Target "+i+" source path",t.source_path,"source_"+i+"/SOURCE.lean.txt");
  eq("Target "+i+" type path",t.type_folder,"source_"+i+"_public_types");
  eq("Target "+i+" object path",t.source_object_path,"source_"+i+"/"+t.module.split(".").at(-1)+".olean");
  eq("Type table "+i+" source",ty.source,t.source);eq("Type table "+i+" driver",ty.driver,t.driver.source);
  eq("Type table "+i+" count",ty.public_type_count,t.driver.public_type_count);
  eq("Type table "+i+" audits",ty.ordered_qualified_audits,t.ordered_audits);
 }
 eq("Source bytes sum",P.targets.reduce((n,t)=>n+t.source.bytes,0),94027);
 eq("Driver bytes sum",P.targets.reduce((n,t)=>n+t.driver.source.bytes,0),34556);
 eq("Public types sum",P.targets.reduce((n,t)=>n+t.driver.public_type_count,0),67);
 eq("Ordered source audits sum",P.targets.reduce((n,t)=>n+t.ordered_audits.length,0),40);
 const ap=P.adopted_guard27,p=D.provider,r=ap.expected_restore_record;
 eq("Additive descriptor identity",ap.descriptor,pin(I.descriptor.pin));eq("Additive helper identity",ap.helper,pin(I.helper.pin));
 eq("Manifest new descriptor",ap.descriptor,M.adopted_guard27_descriptor);eq("Manifest new helper",ap.helper,M.adopted_guard27_helper);
 eq("Whole exact new provider",ap.provider,p);
 eq("Exact whole latest27 authority snapshot",P.guard27_consumption_snapshot,M.guard27_consumption_snapshot);
 eq("Authority snapshot descriptor",P.guard27_consumption_snapshot,D.authorities);
 eq("Retained object manifest",ap.retained,M.adopted_guard27_retention);
 eq("Retained object descriptor",ap.retained,{path:p.retained_path,pin:p.object});
 eq("Current source0 uses restored module",P.targets[0].imports,[p.module]);
 eq("New provider outside fresh source identities",P.targets.some(t=>t.source.git_blob===p.source.git_blob),false);
 eq("New provider outside base38 omission allowlist",P.providers.some(t=>t.transport.retained_path===ap.retained.path),false);
 eq("New provider original type count",ap.original_public_types,24);eq("New provider audits",ap.original_ordered_audits,4);
 eq("No new copied type or audit credit",ap.new_type_or_audit_credit,0);
 const wantRecord={index:40,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,original_public_types:24,original_ordered_audits:p.ordered_audits,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:ap.retained,new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0};
 eq("Derived full native restore record",r,wantRecord);
 const rp=H.textPin(H.canonical(r));eq("Whole restore record digest",ap.expected_restore_record_digest,{bytes:rp.bytes,sha256:rp.sha256});
 const wantResult={schema:"P196_GUARD28_ADOPTED_GUARD27_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",descriptor:ap.descriptor,original_adoption:D.authorities.adoption,copies:[r],retained_and_fully_emitted:[ap.retained],counts:D.counts,original_qualification_scope_unchanged:true,new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0};
 eq("Derived full native copy result",ap.expected_result,wantResult);
 eq("New restore receipt path",ap.restore_receipt_path,"restored_40/RESTORE_RECEIPT.json");
 eq("New result path",ap.result_path,"RESTORED_ADOPTED_GUARD27.json");
 eq("New descriptor path",ap.descriptor_path,"adopted_guard27_evidence/DESCRIPTOR.json");
 eq("New source path",ap.source_path,"adopted_guard27_evidence/SOURCE.lean.txt");
 eq("New imported driver path",ap.driver_path,"adopted_guard27_evidence/AUDIT.lean.txt");
 eq("Six complete original authority documents",Object.keys(ap.authorities).sort(),["adoption","batch","cache","custody","inventory","runtime"]);
 for(const[k,v]of Object.entries(ap.authorities)){eq("New authority pin "+k,v.pin,D.authorities[k]);eq("New authority path "+k,v.path,"adopted_guard27_evidence/"+k.toUpperCase()+".json");}
 eq("Ten original evidence streams",Object.keys(ap.evidence).length,10);
 eq("Exact complete evidence keyset",Object.keys(ap.evidence).sort(),Object.keys(p.evidence).sort());
 for(const[k,v]of Object.entries(ap.evidence)){eq("New evidence pin "+k,v.pin,p.evidence[k]);eq("New evidence path "+k,v.path,"adopted_guard27_evidence/"+k+".original");ok("Historical evidence cannot be a current entry marker "+k,!/(?:SOURCE_CONSUMED|PROCESS_STARTED|AUDIT_ENTRY)\.json$/.test(v.path));}
 eq("Original adoption source identity",A.source_and_type_admissions[0].source,p.source);
 eq("Original adoption complete row digest",H.textPin(H.canonical(A.source_and_type_admissions[0])+"\n"),p.qualification.whole_row_digest);
 eq("Original admission status exactly bound",A.status,"EXACT_ORIGINAL_PARTITION_ADOPTED");
 eq("Original admission only one",A.source_and_type_admissions.length,1);
 eq("Original admission zero replay",A.provider_recompilations,0);
 eq("Original declared mixed source entries",D.original_partition.source_entries,2);eq("Original declared mixed type entries",D.original_partition.type_entries,1);
 eq("Original failed count preserved",D.original_partition.rejected,1);eq("Original uninvoked count preserved",D.original_partition.uninvoked,5);
 const addedStart=S.indexOf(" let addedResult27=null;"),addedEnd=S.indexOf(" const savedRestored=",addedStart),added=S.slice(addedStart,addedEnd);
 const obligations=[
 'const addedObject=await bytes(ap.retained.path,ap.retained.pin);',
 'await bytes(ap.source_path,ap.provider.source);await bytes(ap.driver_path,ap.provider.driver);',
 'for(const [name,r]of Object.entries(ap.authorities))oldDocs[name]=await json(r.path,r.pin);',
 'for(const [name,r]of Object.entries(ap.evidence))oldEvidence[name]=await bytes(r.path,r.pin);',
 'oldDocs.adoption?.status==="EXACT_ORIGINAL_PARTITION_ADOPTED"',
 'oldQualified?.status==="PASS"&&oldQualified?.usable_fresh_object===true',
 'oldSource?.status==="PASS"&&oldSource?.exit_code===0',
 'oldType?.status==="PASS"&&oldType?.exit_code===0&&oldType?.public_type_count===24',
 'eq("Original qualification retains complete source receipt",oldQualified?.original,oldSource);',
 'eq("Original qualification retains complete type receipt",oldQualified?.imported_type_audit,oldType);',
 'eq("Original27 whole prior40 rows",oldDocs.batch?.restored_original_cache,restored);',
 'eq("Original27 cached prior40 rows",oldDocs.cache?.restored_rows,restored);',
 'eq("Original source0 exact copied object",oldSource?.candidate_object,ap.provider.object);',
 'eq("Original source0 exact full-type driver",oldType?.source,ap.provider.driver);',
 'audits(oldEvidence.source_stdout,ap.provider.ordered_audits,"Preserved original27 source")',
 'audits(oldEvidence.type_stdout,ap.provider.ordered_audits,"Preserved original27 types")',
 'cloudInventory.adopted_guard27_saved_object,{...ap.retained,retained:true,fully_emitted:true,copy_result:verified.get(ap.result_path),complete:true}',
 '!priorWitnesses.has(ap.retained.path)&&!expectedPrior.some(r=>r.path===ap.retained.path)',
 'if(addedObject!==null&&findings.length===additionalBefore)ready.add(ap.provider.module);',
 'ready.size===41&&restored.length===41'
 ];
 for(const x of obligations)ok("New admission body obligation "+x,added.includes(x));
 const currentObligations=[
 'record.guard27_consumption_snapshot,P.guard27_consumption_snapshot',
 'record.adopted_guard27_descriptor,P.adopted_guard27.descriptor',
 'record.adopted_guard27_restore_result,addedResult27',
 'entered.length+uninvoked.length===6',
 'batch.prior_fresh_objects_copied===16','batch.saved_git_objects_copied===41',
 'cache.prior_ready_object_count===41','cache.copied_dependency_count===41',
 'cache.native_objects_copied===16','cache.required_prior_object_bytes===31745776',
 'cache.saved_git_objects_copied===41',
 'if(complete)ok("Uninvoked has genuine unavailable import "+t.module,blocked.length>0);',
 'cache.verified_new_guard_objects,fresh',
 'adoptable_new_sources:complete&&findings.length===0?candidates:[]'
 ];
 for(const x of currentObligations)ok("Current result gate "+x,S.includes(x));
 eq("Schema current source",C.observer,pin(I.source.pin));eq("Schema current plan",C.expected_plan,pin(I.plan.pin));
 eq("Schema export","observeOriginalGuard28(planRaw, input, readMember)",C.exported_function);
 eq("Schema actual current input",C.input.schema,"P196_GUARD28_ORIGINAL_RESULT_INPUT_V1");
 eq("Schema total prior objects",C.fixed_scope.total_prior.objects,41);
 eq("Schema native prior objects",C.fixed_scope.total_prior.native,16);
 eq("Schema external prior objects",C.fixed_scope.total_prior.external,25);
 eq("Schema saved object bytes",C.fixed_scope.total_prior.object_bytes,31745776);
 eq("Schema retained payload bytes",C.fixed_scope.total_prior.payload_bytes,22446153);
 eq("Schema fixed fresh targets",C.fixed_scope.fresh,{sources:6,types:67,ordered_source_audits:40,source_bytes:94027,driver_bytes:34556});
 eq("Schema exact new original27 scope",C.fixed_scope.additional_guard27,{objects:1,object_bytes:601872,original_public_types:24,original_ordered_audits:4,new_credit:0,fully_emitted:true,old_source_or_type_replays:0});
 eq("Schema old subset remains literal",C.required_result_paths.subset,"RESTORED_GUARD23_SUBSET.json");
 eq("Schema old subset type remains literal",C.required_result_paths.subset_schema,"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1");
 eq("Schema batch current",C.required_result_paths.current_batch_schema,"P196_ORIGINAL_GUARD28_COMPLETE_BATCH_V1");
 eq("Schema cache current",C.required_result_paths.current_cache_schema,"P196_ORIGINAL_GUARD28_FRESH_CACHE_V1");
 eq("Schema added receipt exact",C.required_result_paths.additional_guard27_receipt,ap.restore_receipt_path);
 eq("Schema added result exact",C.required_result_paths.additional_guard27_copy_result,ap.result_path);
 eq("Schema added retained object exact",C.required_result_paths.additional_guard27_object,ap.retained.path);
 const findings=checks.filter(x=>!x.pass);
 return {schema:"P196_FRONTIER_GUARD28_OBSERVER_CORE_PEER_CHECKS_V1",comparisons:checks.length,findings,checks,execution:{observer_on_actual_evidence:0,source_provider_type_or_controller:0,endpoints:0,refs:0}};
}
