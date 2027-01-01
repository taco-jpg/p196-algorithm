function checkObserver38(D,H){
 const checks=[],findings=[];const ok=(name,value)=>{const r={name,pass:!!value};checks.push(r);if(!r.pass)findings.push(r);};
 const eq=(name,a,b)=>ok(name,H.equal(a,b));
 const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 const P=JSON.parse(D.plan_raw),old=JSON.parse(D.parent_plan_raw),m=D.manifest,d=D.descriptor,source=D.source;
 eq("Current source exact pin",H.textPin(source),D.source_pin);eq("Current plan exact pin",H.textPin(D.plan_raw),D.plan_pin);
 eq("Immutable plan literal",JSON.parse(source.match(/const pp=(\{[^\n]+\});/)[1]),D.plan_pin);
 ok("No actual observer call",!source.includes("observeOriginalGuard38(")||source.match(/observeOriginalGuard38\(/g).length===1);
 const a=D.inverse;let f=D.parent_source;
 for(const [i,r]of a.regions.entries()){ok("Forward source region "+i,f.slice(r.offset,r.offset+r.before.length)===r.before);f=f.slice(0,r.offset)+r.after+f.slice(r.offset+r.before.length);}
 eq("Whole source forward",f,source);
 for(const [i,r]of a.regions.slice().reverse().entries()){ok("Reverse source region "+i,f.slice(r.offset,r.offset+r.after.length)===r.after);f=f.slice(0,r.offset)+r.before+f.slice(r.offset+r.after.length);}
 eq("Whole source inverse",f,D.parent_source);
 function inverseObject(inv,beforeRaw,afterRaw,label){
  const before=JSON.parse(beforeRaw),after=JSON.parse(afterRaw);
  function run(base,side,order){const x=JSON.parse(JSON.stringify(base));for(const r of inv.fields){if(r["had_"+side])x[r.key]=r[side];else delete x[r.key];}return JSON.stringify(Object.fromEntries(order.map(k=>[k,x[k]])),null,2)+"\n";}
  eq(label+" forward",run(before,"after",inv.key_order_after),afterRaw);eq(label+" inverse",run(after,"before",inv.key_order_before),beforeRaw);
 }
 inverseObject(D.plan_inverse,D.parent_plan_raw,D.plan_raw,"Whole plan");
 inverseObject(D.schema_inverse,D.parent_schema_raw,D.schema_raw,"Whole schema");
 const changed=new Set(D.plan_inverse.fields.map(x=>x.key));
 for(const k of Object.keys(old))if(!changed.has(k))eq("Inherited plan field "+k,P[k],old[k]);
 const oldStart=D.parent_source.indexOf(" const restored=[],ready=new Set();"),oldEnd=D.parent_source.indexOf("\n const savedRestored=");
 ok("Entire old59 restoration reader literal",source.includes(D.parent_source.slice(oldStart,oldEnd)));
 const loopStart=" const savedRestored=[...restored];",loopEnd=' ok("Batch exact origin/control identities"';
 const oldLoop=D.parent_source.slice(D.parent_source.indexOf(loopStart),D.parent_source.indexOf(loopEnd));
 const newLoop=source.slice(source.indexOf(loopStart),source.indexOf(loopEnd));
 eq("Entire source/type/disposition loop literal except generation path/origin",newLoop,oldLoop.replace('"/p196-original-guard37-"','"/p196-original-guard38-"').replace('origin:"ORIGINAL_GUARD37_SOURCE_BUILD"','origin:"ORIGINAL_GUARD38_SOURCE_BUILD"'));
 ok("Normal complete uninvoked still requires unavailable imports",newLoop.includes('if(complete)ok("Uninvoked has genuine unavailable import "+t.module,blocked.length>0);'));
 eq("Same historical35 plan",P.historical_guard35_pre_entry_failure,old.historical_guard35_pre_entry_failure);
 eq("Exact manifest",P.manifest,D.manifest_pin);eq("Exact selection",P.selection,D.selection_pin);eq("Exact frozen controls",P.frozen,D.frozen);
 eq("Exact current counts",P.counts,m.counts);eq("Exact current980",P.current_consumption_context,m.current_consumption_context);
 eq("Original37 snapshot",P.guard37_consumption_snapshot,d.authorities);eq("Original37 original targets",P.adopted_guard37.original_targets,d.original_targets);
 eq("Original37 descriptor providers",P.adopted_guard37.providers,d.providers);eq("Original37 original partition",P.adopted_guard37.original_partition,d.original_partition);
 eq("Original37 inherited snapshots",P.adopted_guard37.inherited_snapshot_fields,d.inherited_snapshot_fields);
 eq("Original37 closed adoption",D.adoption,d.expected_original_adoption);eq("Original37 archive custody",D.custody,d.expected_root_custody);
 eq("Original37 inventory pin",H.textPin(D.inventory_raw),d.authorities.inventory);
 eq("Original37 archive pin",D.inventory.archive,D.custody.archive);
 const inputStart=source.indexOf(' eq("Actual current input verification",iv,{')+' eq("Actual current input verification",iv,'.length;
 const inputEnd=source.indexOf(");\n if(findings.length!==inputBefore)",inputStart);
 const expectedInput=Function("P","m","return ("+source.slice(inputStart,inputEnd)+");")(P,m);
 const nativeInput=Object.fromEntries(D.inherited_fields.filter(k=>k.endsWith("_descriptor")||k.endsWith("_snapshot")).map(k=>[k,m[k]]));
 Object.assign(nativeInput,{
 status:"EXACT_FIXED77_TEN_SOURCE_INPUTS_VERIFIED",selection:m.selection,source_bundle:m.source_bundle,public_types:m.public_types,
 prior_descriptor:m.prior_descriptor,saved_carrier_catalog:m.saved_carrier_catalog,current_consumption_context:m.current_consumption_context,
 current_owner_qualification:m.current_owner_qualification,current_dependency_bindings:m.current_dependency_bindings,
 historical_original36_manifest:m.historical_original36_manifest,historical_original37_manifest:m.historical_original37_manifest,
 guard37_consumption_snapshot:m.guard37_consumption_snapshot,adopted_guard37_descriptor:m.adopted_guard37_descriptor,
 providers_to_copy:77,saved_git_providers_to_copy:77,first_carrier_provider_to_copy:0,native_providers_to_copy:52,external_providers_to_copy:25,
 provider_object_bytes:47937200,new_external_archive_acquisitions_planned:0,new_sources:10,new_source_bytes:86723,
 new_full_public_types:20,new_ordered_source_audits:17,excluded_previously_entered_or_qualified_source_ids:980,
 restored_provider_compiler_invocations:0,prior_passed_type_audit_reexecutions:0,external_new_full_public_type_credit:0,
 old_archive_downloads:0,old_original_endpoint_requests:0,historical_registry_or_ledger_writes:0});
 eq("Whole native INPUTS_VERIFIED fields",expectedInput,nativeInput);
 for(const [j,t]of m.build_order.entries()){
  const q=P.targets[j],dig=H.textPin(canonical(t));
  eq("Target source "+j,q.source,t.source);eq("Target driver "+j,q.driver,t.public_type_audit);
  eq("Target full digest "+j,q.whole_target_digest,{sha256:dig.sha256,bytes:dig.bytes});
  eq("Target imports "+j,q.imports,t.imports);eq("Target audits "+j,q.ordered_audits,t.audits);
  eq("Target full-type count "+j,q.driver.public_type_count,t.public_type_count);
  eq("Target API "+j,q.source_api,t.author_api);eq("Target peer "+j,q.closed_source_peer,t.independent_peer);
 }
 const originalMembers=new Map(D.inventory.files.map(x=>[x.path,x.pin]));
 for(const [j,p]of d.providers.entries()){
  const ap=P.adopted_guard37,r=ap.expected_records[j],ad=D.adoption.source_and_type_admissions[j];
  eq("Provider identity "+j,ap.providers[j],p);ok("Provider original/global index "+j,p.original_index===j&&p.index===59+j&&r.index===59+j);
  eq("Provider full admission digest "+j,H.textPin(canonical(ad)+"\n"),p.qualification.whole_row_digest);
  for(const k of ["module","source","object","driver"])eq("Provider "+k+" "+j,p[k],ad[k]);
  eq("Provider expected record source/object "+j,{source:r.source,object:r.object},{source:p.source,object:p.object});
  eq("Provider expected qualification "+j,r.original_qualification_locator,{document:p.qualification.document,path:p.qualification.path});
  eq("Provider exact full type count "+j,r.original_public_types,ad.public_types);
  eq("Provider exact ordered audits "+j,r.original_ordered_audits,ad.ordered_source_audits);
  eq("Provider retained path "+j,r.retained_and_fully_emitted,m.adopted_guard37_retention[j]);
  ok("Provider no new credit "+j,r.new_full_public_type_credit===0&&r.new_external_archive_acquisitions===0&&r.source_compiler_invocations===0&&r.provider_compiler_invocations===0&&r.imported_type_audit_invocations===0);
  eq("Provider source entry binding "+j,d.original_targets[j].source,p.source);eq("Provider type entry binding "+j,d.original_targets[j].public_type_audit.source,p.driver);
  eq("Provider qualified result "+j,D.batch.results[j].source,p.source);eq("Provider full-type result "+j,D.batch.imported_type_audit_results[j].source,p.driver);
  for(const q of p.original_members)eq("Provider original member "+j+" "+q.path,originalMembers.get(q.path),q.pin);
  eq("Provider evidence order "+j,Object.keys(ap.evidence[j]),Object.keys(p.evidence));
  for(const [k,v]of Object.entries(p.evidence))eq("Provider evidence "+j+" "+k,ap.evidence[j][k],{path:"adopted_guard37_evidence/source_"+j+"/"+k+".original",pin:v});
 }
 eq("Result exact18 records",P.adopted_guard37.expected_result.copies,P.adopted_guard37.expected_records);
 eq("Result exact counts",P.adopted_guard37.expected_result.counts,d.counts);
 eq("Result exact retention",P.adopted_guard37.expected_result.retained_and_fully_emitted,m.adopted_guard37_retention);
 return{schema:"P196_GUARD38_OBSERVER_AUTHOR_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,
 execution:{actual_observer_invocations:0,native_or_helper_invocations:0,original_endpoints:0,ref_changes:0}};
}