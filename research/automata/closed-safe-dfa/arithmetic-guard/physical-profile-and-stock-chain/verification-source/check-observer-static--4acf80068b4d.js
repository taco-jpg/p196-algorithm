function checkGuard23ObserverStatic(I,H){
 const {textPin,canonical,equal}=H,checks=[],ok=(name,b)=>checks.push({name,pass:!!b}),eq=(n,a,b)=>ok(n,equal(a,b)),P=I.plan.value,m=I.manifest.value,d=I.descriptor.value,c=I.catalogue.value;
 const dig=v=>{const p=textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 for(const [name,w]of Object.entries(I))if(w&&w.raw!==undefined&&w.pin)eq("Whole input identity "+name,textPin(w.raw),w.pin);
 eq("Parent observer",P.parent_observer,I.parent.pin);eq("Exact current plan bound by source",I.source.raw.includes(JSON.stringify(I.plan.pin)),true);
 eq("Frozen controller",P.frozen.controller,I.controller.pin);eq("Frozen authority",P.frozen.authority,I.authority.pin);eq("Frozen workflow",P.frozen.workflow,I.workflow.pin);
 eq("Manifest",P.manifest,I.manifest.pin);eq("Selection",P.selection,I.selection.pin);eq("Interface",P.interface,I.interface.pin);
 eq("Exact all current counts",P.counts,m.counts);eq("Exact official runtime",P.runtime,m.runtime);eq("Exact limits",P.limits,m.limits);
 eq("Exact historical22 snapshot",P.guard22_snapshot,m.guard22_snapshot);eq("Prior descriptor",P.prior_descriptor,I.descriptor.pin);
 eq("Prior catalogue",P.prior_carrier_catalog,I.catalogue.pin);eq("Unchanged outside-cone policy",P.global_qualification_policy,m.global_qualification_policy);
 eq("37 current saved providers",P.providers.length,37);eq("Seven current targets",P.targets.length,7);
 const docs={guard22_cache:I.old_cache.value,guard22_adoption:I.old_adoption.value};
 for(const p of P.providers){
  const r=d.saved_git_providers.find(x=>x.module===p.module),route=c.rows[p.index],b=r.qualification,q=b.path.reduce((v,k)=>v[k],docs[b.authority]);
  for(const key of ["module","source","object","imports"])eq("Prior "+p.index+" "+key,p[key],r[key]);
  eq("Prior exact route "+p.index,p.catalogue_row,route);eq("Prior transport "+p.index,p.transport.payload,route.payload);
  const locator={document:d.authorities[b.authority],path:b.path},digest=textPin(canonical(q)+"\n");
  eq("Original qualification LF digest "+p.index,p.original_qualification_digest,digest);eq("Original whole locator "+p.index,p.original_qualification_locator,locator);
  const record={module:r.module,source:r.source,object:r.object,imports:r.imports,kind:route.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:locator,original_qualification_digest:digest,original_qualification_scope_unchanged:true,retained_carrier:route,new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0};
  eq("Exact current RESTORE_RECEIPT digest "+p.index,p.expected_restore_record_digest,dig(record));
 }
 for(const t of P.targets){
  const row=m.build_order[t.index];for(const key of ["index","module","source","role","imports","relative_source","evidence_kind"])eq("Target "+t.index+" "+key,t[key],row[key]);
  eq("Target compact digest "+t.index,t.whole_target_digest,dig(row));eq("Target exact type driver "+t.index,t.driver,row.public_type_audit);eq("Target full audit order "+t.index,t.ordered_audits,row.audits);eq("Target literal audit order "+t.index,t.literal_ordered_audits,row.literal_ordered_audits);
  eq("Target API "+t.index,t.source_api,row.author_api);eq("Target source peer "+t.index,t.closed_source_peer,row.independent_peer);
 }
 eq("Current COPY1 descriptor",P.new_external_carriers.descriptor,I.copy1.pin);
 eq("Current COPY1 complete fields",P.new_external_carriers.descriptor_document,I.copy1.value);
 eq("Current original receipt digest",P.new_external_carriers.original_receipt_digest,dig(I.original.value));
 eq("Original receipt full pin",P.new_external_carriers.original_receipt,I.original.pin);
 eq("Current original format digest",P.new_external_carriers.format_derivation_digest,dig(I.format.value));
 eq("One exact new external object",P.new_external_carriers.provider.object.bytes,488872);
 eq("No full-type credit",P.new_external_carriers.counts.new_full_public_type_credit,0);
 eq("Six original audit names",P.new_external_carriers.provider.exact_ordered_audit_names.length,6);
 const inv=I.inverse.value;eq("Inverse complete parent",inv.before_utf8,I.parent.raw);eq("Inverse complete source",inv.after_utf8,I.source.raw);
 let f=inv.before_utf8;for(const op of inv.operations){eq("Forward region "+op.index,f.slice(op.start_utf16,op.start_utf16+op.before.length),op.before);f=f.slice(0,op.start_utf16)+op.after+f.slice(op.start_utf16+op.before.length);}
 eq("Whole forward result",f,I.source.raw);
 for(const op of inv.operations.slice().reverse()){eq("Reverse region "+op.index,f.slice(op.start_utf16,op.start_utf16+op.after.length),op.after);f=f.slice(0,op.start_utf16)+op.before+f.slice(op.start_utf16+op.after.length);}
 eq("Whole reverse result",f,I.parent.raw);
 const head=s=>s.slice(0,s.indexOf("async function observeOriginalGuard")),loop=s=>s.slice(s.indexOf(' const failure=await json("CONTROLLER_FAILURE.json"'),s.indexOf(' ok("Batch exact origin/control identities"'));
 eq("All hash/canonical/byte/UTF8 helpers literal",head(I.source.raw),head(I.parent.raw));
 eq("Whole source/type/disposition gate literal",loop(I.source.raw),loop(I.parent.raw).replace('"/p196-original-guard22-"','"/p196-original-guard23-"').replace('"ORIGINAL_GUARD22_SOURCE_BUILD"','"ORIGINAL_GUARD23_SOURCE_BUILD"'));
 ok("Current native stores direct COPY1 result",I.main.raw.includes('"copy_only_run_normalize_result":copy_result'));
 ok("Observer joins direct COPY1 result",I.source.raw.includes('record.copy_only_run_normalize_result,copyResult'));
 ok("Actual inventory required",I.source.raw.includes('actualCatalogue!==null&&cloudInventory!==null'));
 ok("Both new archive bytes required",I.source.raw.includes('outerBytes!==null&&innerBytes!==null'));
 ok("Only37 original payload witnesses",I.source.raw.includes('markers.length===37'));
 ok("New source/type scope never omitted",I.source.raw.includes('cloudInventory.new_normalize_object_or_archive_payloads_omitted===0'));
 eq("Schema export",I.schema.value.exported_function,"observeOriginalGuard23(planRaw, input, readMember)");
 eq("20 actual synthetic cases",I.tests.value.executed_cases,20);eq("20 passing cases",I.tests.value.passed,20);eq("No synthetic test failures",I.tests.value.failures,[]);
 ok("Unused tests explicitly listed",I.tests.value.defined_but_not_run.length===9);
 return{schema:"P196_GUARD23_OBSERVER_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,actual_evidence_used:false,source_controller_provider_audit_endpoint_execution:0};
}

