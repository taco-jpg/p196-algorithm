function reviewSaved50(raws, inputs, H) {
  const rows=[];
  const eq=(id,a,b)=>rows.push({id,pass:H.equal(a,b)});
  const ok=(id,v)=>eq(id,Boolean(v),true);
  const J=n=>JSON.parse(raws[n]);
  const pin=n=>inputs.inputs[n];
  for(const [name,p] of Object.entries(inputs.inputs)) eq("input."+name,H.textPin(raws[name]),p);
  const d=J("descriptor"), f=J("interface"), api=J("api"), inv=J("inverse");
  const a=J("adoption"),c=J("custody"),i=J("inventory"),b=J("batch"),k=J("cache");
  const m=J("original_manifest"),r=J("runtime"),ctx=J("context");
  const parent=J("parent_peer"),op=J("observer_peer"),p=d.providers[0];
  const source=raws.source,driver=raws.driver,helper=raws.helper;
  const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):
    Array.isArray(x)?"["+x.map(canonical).join(",")+"]":
    "{"+Object.keys(x).sort().map(z=>JSON.stringify(z)+":"+canonical(x[z])).join(",")+"}";
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  const reports=s=>[...s.matchAll(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g)].map(x=>({
    declaration:x[1],axioms:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));
  eq("whole_inverse.before_pin",H.textPin(inv.before_utf8),inv.before);
  eq("whole_inverse.after_pin",H.textPin(inv.after_utf8),inv.after);
  eq("whole_inverse.before_is_saved49",inv.before,d.parent_saved49.manifest_bindings.adopted_guard30_helper);
  eq("whole_inverse.after_current",inv.after,pin("helper"));
  eq("whole_inverse.current_complete",inv.after_utf8,helper);
  eq("whole_inverse.region_count",inv.regions.length,70);
  let working=inv.before_utf8;
  inv.regions.forEach((x,j)=>{
    eq("whole_inverse.forward."+j,working.slice(x.start_utf16,x.start_utf16+x.before.length),x.before);
    working=working.slice(0,x.start_utf16)+x.after+working.slice(x.start_utf16+x.before.length);
  });
  eq("whole_inverse.forward_complete",working,helper);
  inv.regions.slice().reverse().forEach((x,j)=>{
    eq("whole_inverse.reverse."+j,working.slice(x.start_utf16,x.start_utf16+x.after.length),x.after);
    working=working.slice(0,x.start_utf16)+x.before+working.slice(x.start_utf16+x.after.length);
  });
  eq("whole_inverse.reverse_complete",working,inv.before_utf8);
  const correction=J("correction"),oldHelper=raws.held_helper;
  eq("correction.before_identity",H.textPin(oldHelper),correction.before);
  eq("correction.after_identity",correction.after,pin("helper"));
  eq("correction.before_complete",correction.before_utf8,oldHelper);
  eq("correction.after_complete",correction.after_utf8,helper);
  eq("correction.one_region",correction.regions.length,1);
  const cr=correction.regions[0];
  eq("correction.exact_span",oldHelper.slice(cr.start_utf16,cr.start_utf16+cr.before.length),cr.before);
  eq("correction.forward",oldHelper.slice(0,cr.start_utf16)+cr.after+oldHelper.slice(cr.start_utf16+cr.before.length),helper);
  eq("correction.actual_array",Array.isArray(i.published_unique_blobs),true);
  eq("correction.actual_cardinality",i.published_unique_blobs.length,222);
  ok("correction.current_len_predicate",helper.includes('len(i["published_unique_blobs"])==222'));
  eq("correction.descriptor_unchanged",correction.descriptor_unchanged,pin("descriptor"));

  eq("subject.helper",api.subject.helper,pin("helper"));
  eq("subject.descriptor",api.subject.descriptor,pin("descriptor"));
  eq("subject.interface",api.subject.interface,pin("interface"));
  eq("api.helper_complete",api.complete_helper_utf8,helper);
  eq("api.descriptor_complete",api.complete_descriptor,d);
  eq("api.interface_complete",api.interface_full,f);
  eq("api.inverse",api.whole_inverse,pin("inverse"));
  eq("api.region_count",api.source_regions,70);
  eq("api.scope",api.scope,d.counts);
  eq("api.current_authority",api.current_original_authority,d.authorities);
  eq("api.context",api.current947_consumption,pin("context"));
  eq("parent.closed_review",d.parent_saved49.closed_component_peer,pin("parent_peer"));
  eq("parent.closed_findings",parent.open_findings,[]);
  eq("parent.helper_literal",parent.subject.helper,d.parent_saved49.manifest_bindings.adopted_guard30_helper);
  eq("parent.descriptor_literal",parent.subject.descriptor,d.parent_saved49.manifest_bindings.adopted_guard30_descriptor);
  eq("parent.fifteen_bindings",Object.keys(d.parent_saved49.manifest_bindings).length,15);
  for(const [name,v] of Object.entries(d.parent_saved49.manifest_bindings))
    eq("parent.actual_manifest."+name,v,m[name]);
  eq("parent.api_bindings",api.parent.manifest_bindings,d.parent_saved49.manifest_bindings);
  eq("parent.providers49",b.restored_original_cache.length,49);
  eq("parent.batch_cache_complete_literal",b.restored_original_cache,k.restored_rows);
  b.restored_original_cache.forEach((row,j)=>eq("parent.row."+j,row,k.restored_rows[j]));
  eq("parent.bytes49",k.restored_rows.reduce((s,x)=>s+x.object.bytes,0),34788784);
  eq("parent.native_affine24",k.native_restored_rows.length,24);
  eq("parent.external25",k.root361_restored_rows.length,25);
  eq("parent.module_uniqueness",new Set(k.restored_rows.map(x=>x.module)).size,49);
  ok("parent.new_module_absent",!k.restored_rows.some(x=>x.module===p.module));
  for(const n of p.imports) ok("parent.new_import_ready."+n,k.restored_rows.some(x=>x.module===n));
  for(const name of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot",
      "guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot",
      "guard29_consumption_snapshot","guard30_consumption_snapshot","saved_affine_snapshot"]) {
    eq("parent.snapshot.batch_cache."+name,b[name],k[name]);
    eq("parent.snapshot.actual_manifest."+name,b[name],m[name]);
  }

  eq("adoption.schema",a.schema,"P196_GUARD31_ROOT_ORIGINAL_PARTITION_ADOPTION_V1");
  eq("adoption.status",a.status,"VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION");
  eq("adoption.findings",a.findings,[]);
  eq("adoption.comparisons",a.comparisons,1658);
  for(const name of ["custody","inventory","observer_result","observer_peer"])
    eq("adoption.authority."+name,a[name],d.authorities[name==="observer_result"?"observation":name]);
  eq("adoption.original_count",a.original_provider_count,49);
  eq("adoption.new_count",a.provider_count_after_admission,50);
  eq("adoption.added_bytes",a.new_original_object_bytes,544112);
  eq("adoption.partition",[a.source_and_type_admissions.length,a.rejected_sources.length,a.consumed.length,a.uninvoked.length],[1,1,2,12]);
  eq("adoption.consumed",a.consumed,d.original_partition.consumed);
  eq("adoption.uninvoked",a.uninvoked.map(x=>x.source),d.original_partition.uninvoked_sources);
  eq("observer.closed_status",op.status,"CLOSED_CURRENT_OBSERVER_SOURCE_PLAN_SCHEMA_UNCHANGED");
  eq("observer.closed_findings",op.open_findings,[]);
  eq("observer.source",op.subject.source,a.observer);
  eq("observer.plan",op.subject.plan,a.observer_plan);
  eq("context.count",ctx.count,947);
  eq("context.unique_count",new Set(ctx.excluded_source_ids).size,947);
  eq("context.entered",ctx.entered_guard31,a.consumed);
  eq("context.entered_count",ctx.entered_guard31_count,2);
  eq("context.uninvoked",ctx.guard31_uninvoked,a.uninvoked);
  for(const x of a.consumed) ok("context.consumed."+x.index,ctx.excluded_source_ids.includes(x.source.git_blob));
  for(const x of a.uninvoked) ok("context.uninvoked_not_consumed."+x.index,!ctx.excluded_source_ids.includes(x.source.git_blob));
  eq("custody.schema",c.schema,"P196_GUARD31_ROOT_ORIGINAL_CUSTODY_V1");
  eq("custody.status",c.status,"COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION");
  for(const name of ["inventory","batch","cache"]) eq("custody."+name,c[name],d.authorities[name]);
  eq("custody.manifest",c.manifest,d.original_manifest);
  eq("custody.original_manifest",d.original_manifest,pin("original_manifest"));
  eq("custody.origin",[c.run_id,c.job_id,c.activation_commit,c.attempt],
    [a.origin.run_id,a.origin.job_id,a.origin.activation_commit,a.origin.attempt]);
  eq("custody.batch_origin",[c.run_id,c.activation_commit,c.attempt],[b.run_id,b.head,b.attempt]);
  eq("custody.authenticated",c.root_authenticated_original_custody,true);
  eq("custody.complete",c.complete_output_inventory,true);
  for(const n of ["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"])
    eq("custody.zero."+n,c.execution_facts[n],0);
  eq("inventory.counts",i.counts,{files:245,chunks:532,raw_bytes:12683917,binary_files:13});
  const members=Object.fromEntries(i.files.map(x=>[x.path,x.pin]));
  eq("inventory.paths",Object.keys(members).length,245);
  eq("inventory.batch",members["control_evidence/BATCH_RECEIPT.json"],d.authorities.batch);
  eq("inventory.cache",members["control_evidence/FRESH_CACHE_MANIFEST.json"],d.authorities.cache);
  eq("inventory.runtime",members["control_evidence/RUNTIME.json"],d.authorities.runtime);
  eq("batch.schema",b.schema,"P196_ORIGINAL_GUARD31_COMPLETE_BATCH_V1");
  eq("cache.schema",k.schema,"P196_ORIGINAL_GUARD31_FRESH_CACHE_V1");
  eq("batch.entered_indices",b.results.map(x=>x.index),[0,1]);
  eq("batch.entered_disposition",b.results.map(x=>x.status),["PASS","REJECTED"]);
  eq("batch.uninvoked_indices",b.uninvoked.map(x=>x.index),Array.from({length:12},(_,j)=>j+2));
  eq("batch.uninvoked_source",b.uninvoked.map(x=>x.source),d.original_partition.uninvoked_sources);
  eq("batch.source_invocations",[b.source_compiler_invocations,b.new_guard_source_compiler_invocations,b.imported_type_audit_compiler_invocations],[2,2,1]);
  for(const name of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
      "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes",
      "restored_provider_compiler_invocations"]) {
    eq("batch.zero."+name,b[name],0);eq("cache.zero."+name,k[name],0);
  }
  eq("cache.no_compiled_rows",k.rows,[]);
  eq("cache.only_growth",k.verified_new_guard_objects,[{module:p.module,fresh:{source:p.source,object:p.object,index:0,origin:"ORIGINAL_GUARD31_SOURCE_BUILD"}}]);
  eq("runtime.archive",r.archive,m.runtime.archive);
  eq("runtime.executable",r.executable,m.runtime.executable);
  eq("runtime.hydration",r.hydration_receipt,m.runtime.hydration_pin);
  eq("runtime.version",r.version_from_original,m.runtime.version);
  eq("runtime.no_probe",r.version_probe_invocations,0);

  eq("provider.one",d.providers.length,1);
  eq("provider.indices",[p.index,p.original_index],[49,0]);
  eq("provider.module",p.module,"P196.CarrySwitchOriginalProfileGrowth");
  const q=a.source_and_type_admissions[0];
  eq("provider.row_digest",H.textPin(canonical(q)+"\n"),p.qualification.whole_row_digest);
  eq("provider.document",p.qualification.document,d.authorities.adoption);
  eq("provider.path",p.qualification.path,["source_and_type_admissions",0]);
  for(const name of ["module","source","object","driver"]) eq("provider.exact."+name,p[name],q[name]);
  eq("provider.scope",q.status,p.qualification.status);
  eq("provider.type_count",[q.public_types,p.public_type_count],[13,13]);
  eq("provider.source_audits",q.ordered_source_audits,p.ordered_audits);
  eq("provider.type_audits",q.ordered_type_audits,p.ordered_audits);
  eq("provider.audit_count",p.ordered_audits.length,11);
  eq("provider.evidence",p.evidence,q.evidence);
  eq("provider.object_member",p.original_object_member,q.object_member);
  eq("provider.no_new_type_credit",p.qualification.new_public_type_credit,0);
  eq("provider.no_archive",p.archive_acquisitions,0);
  for(const x of p.original_members) eq("provider.member."+x.path,members[x.path],x.pin);
  for(const [name,x] of Object.entries(p.evidence)) eq("provider.evidence_pin."+name,x,pin("evidence_"+name));
  const con=J("evidence_consumed"),start=J("evidence_started"),orig=J("evidence_source_receipt");
  const qual=J("evidence_qualified_receipt"),audit=J("evidence_type_receipt"),entry=J("evidence_type_entry");
  eq("source.original_target",con.target,d.original_targets[0]);
  eq("source.original_build_order",con.target,m.build_order[0]);
  eq("source.consumed_status",con.status,"CONSUMED_BEFORE_PROCESS_ENTRY");
  eq("source.reentry",con.reentry_allowed,false);
  eq("source.unknown_preserved",con.unknown_outcome_requires_preservation,true);
  eq("source.started",[start.module,start.source,start.new_guard_source_compiler_invocations,start.dependency_cache_compiler_invocations],[p.module,p.source,1,0]);
  ok("source.real_pid",start.pid>0);
  eq("source.qualified_batch",qual,b.results[0]);
  eq("source.qualified_original",qual.original,orig);
  eq("source.qualified_audit",qual.imported_type_audit,audit);
  eq("source.qualified_status",[qual.status,qual.usable_fresh_object],["PASS",true]);
  eq("source.receipt_status",[orig.schema,orig.status,orig.exit_code],["P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1","PASS",0]);
  eq("source.receipt_identity",[orig.source,orig.candidate_object,orig.adoptable_object],[p.source,p.object,true]);
  eq("source.original_once",[orig.original_invocations,orig.new_guard_source_compiler_invocations,orig.dependency_cache_compiler_invocations,orig.historical_object_reused],[1,1,0,false]);
  eq("source.limits",orig.limits,m.limits);
  eq("type.batch_receipt",audit,b.imported_type_audit_results[0]);
  eq("type.receipt_status",[audit.schema,audit.status,audit.exit_code],["P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1","PASS",0]);
  eq("type.driver_and_counts",[audit.source,audit.public_type_count,audit.structure_field_count],[p.driver,13,0]);
  eq("type.no_provider_replay",[audit.accepted_provider_source_invocations,audit.original_subject_proof_recompilations],[0,0]);
  eq("type.entry",[entry.schema,entry.source,entry.command,entry.limits,entry.automatic_retry_allowed],
    ["P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",p.driver,audit.command,m.limits,false]);
  eq("source.imports",imports(source),p.imports);
  eq("type.imports",imports(driver),[p.module]);
  eq("source.original_text",H.textPin(source),p.source);
  eq("type.original_text",H.textPin(driver),p.driver);
  eq("type.complete_examples",[...driver.matchAll(/^example\b/gm)].length,13);
  eq("source.audit_labels",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>"N152CarrySeparation.CarrySwitchOriginalProfileGrowth."+x[1]),p.ordered_audits);
  eq("type.audit_labels",[...driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),p.ordered_audits);
  for(const [label,receipt] of [["source",orig],["type",audit]]) {
    for(const name of ["stdout","stderr"]) {
      const raw=raws["evidence_"+label+"_"+name],hp=H.textPin(raw);
      eq(label+"."+name+".bytes",hp.bytes,receipt[name].bytes);
      eq(label+"."+name+".sha256",hp.sha256,receipt[name].sha256);
      if(receipt[name].git_blob) eq(label+"."+name+".git_blob",hp.git_blob,receipt[name].git_blob);
    }
    const parsed=reports(raws["evidence_"+label+"_stdout"]+raws["evidence_"+label+"_stderr"]);
    eq(label+".ordered_reports",parsed,receipt.printed_axioms);
    eq(label+".ordered_names",parsed.map(x=>x.declaration),p.ordered_audits);
    parsed.forEach((z,j)=>ok(label+".clean_axioms."+j,z.axioms.every(n=>["propext","Classical.choice","Quot.sound"].includes(n))));
  }

  const retention={path:p.retained_path,pin:p.object};
  const record={index:49,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,
    status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
    original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},
    original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,
    original_public_types:p.public_type_count,original_ordered_audits:p.ordered_audits,original_driver:p.driver,
    original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:retention,
    new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,
    imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,
    old_archive_downloads:0,historical_registry_or_ledger_writes:0};
  const result={schema:"P196_GUARD32_ADOPTED_GUARD31_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",
    descriptor:pin("descriptor"),original_adoption:d.authorities.adoption,copies:[record],
    retained_and_fully_emitted:[retention],counts:d.counts,original_qualification_scope_unchanged:true,
    new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0};
  eq("result.full_derived_record",f.result.expected.copies,[record]);
  eq("result.full_derived_result",f.result.expected,result);
  eq("result.exact_path",f.result.path,"RESTORED_ADOPTED_GUARD31.json");
  eq("interface.helper",f.helper,pin("helper"));
  eq("interface.descriptor",f.descriptor,pin("descriptor"));
  eq("interface.before",f.before,{providers:49,object_bytes:34788784});
  eq("interface.after",f.after,{providers:50,object_bytes:35332896});
  eq("interface.snapshot",f.manifest_bindings.guard31_consumption_snapshot,d.authorities);
  eq("interface.retention",f.manifest_bindings.adopted_guard31_retention,[retention]);
  eq("interface.carriers",f.output_carriers.fully_emitted_objects,[retention]);
  eq("interface.omission",f.output_carriers.omission_scope,"UNCHANGED_PRIOR38_ONLY");
  eq("counts.provider_total",d.counts.total_qualified_objects,d.parent_saved49.provider_count+1);
  eq("counts.object_total",d.counts.total_object_bytes,d.parent_saved49.object_bytes+p.object.bytes);
  eq("counts.payload_total",d.counts.total_payload_bytes,d.parent_saved49.payload_bytes+p.object.bytes);
  eq("counts.object_parts",d.counts.native_and_affine_object_bytes+d.counts.root361_object_bytes,d.counts.total_object_bytes);
  eq("counts.omission_literal",d.counts.old38_omission_payload_bytes,d.parent_saved49.omission_payload_bytes);
  eq("counts.full_payload_remainder",d.counts.total_payload_bytes-d.counts.old38_omission_payload_bytes,d.counts.fully_emitted_additional_object_bytes);
  eq("counts.full_objects",d.counts.fully_emitted_additional_objects,d.counts.total_qualified_objects-d.parent_saved49.omission_count);
  eq("counts.original_types",d.counts.original_full_public_types_retained,13);
  eq("counts.original_audits",d.counts.original_ordered_source_audits_retained,11);
  eq("counts.new_credit",d.counts.new_full_public_type_credit,0);
  for(const token of ['path.open("xb")','stream.flush();os.fsync(stream.fileno())','path.chmod(0o444)',
    'check(path.read_bytes(),p["object"]','p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST',
    'p["retained_path"] in EMITTED_CLOUD_FILES','p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES',
    'emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)',
    'ready[p["module"]]','restored.append(record)','emit_cloud_files(evidence_root)']) ok("code.required."+token,helper.includes(token));
  ok("code.full_emit_before_ready",helper.indexOf('emit_cloud_files(folder);')<helper.indexOf('ready[p["module"]]='));
  ok("code.output_evidence_before_ready",helper.indexOf('(evidence/"AUDIT.lean.txt").write_bytes(driver)')<helper.indexOf('ready[p["module"]]='));
  ok("code.no_compile_or_archive_calls",!/\b(?:subprocess|Popen|invoke_original_guard|import_type_audit|install_runtime|download|urlopen|extractall)\s*[.(]/.test(helper));
  ok("code.no_omission_mutation",!/(?:PRIOR_CARRIER_ALLOWLIST|OMITTED_PRIOR_CLOUD_FILES)\s*(?:\[[^\n]+\])?\s*=(?!=)/.test(helper));
  ok("code.exclusive_destination",helper.includes('require(not dest.exists(),"Never replace an installed provider")'));
  ok("code.failure_propagates",!/\bexcept\b|\btry\s*:/.test(helper));
  ok("code.result_returns_after_validation",helper.lastIndexOf("return result")>helper.indexOf('Exactly50 saved providers'));
  const map=J("author_map"),append=J("author_append"),index=J("author_index");
  eq("delivery.base_map",append.base_map,pin("author_map"));
  eq("delivery.api",index.API,pin("api"));
  eq("delivery.subject",index.subject,api.subject);
  eq("delivery.counts",index.counts,d.counts);
  const bySha=new Map(Object.values(inputs.inputs).map(x=>[x.git_blob,x]));
  for(const file of [...map.files,...append.files]) {
    const normalized={git_blob:file.git_blob,bytes:file.bytes,sha256:file.sha256};
    eq("delivery.leaf."+file.path,bySha.get(file.git_blob),normalized);
  }
  eq("qualification.prose_observation_present",
    f.qualification.includes("rejection/uninvoked rows remain historical and consumed"),true);
  const findings=rows.filter(x=>!x.pass);
  return {schema:"P196_SAVED50_INDEPENDENT_STATIC_CHECKS_V1",
    status:findings.length?"FINDINGS":"PASS",comparisons:rows.length,findings,
    checks:rows,metadata_qualification:{
      preserved_interface:pin("interface"),field:["qualification"],
      clarification:"Only the two original31 entered identities are consumed. The twelve explicit uninvoked identities remain unconsumed and eligible subject to the later gate. Helper/adoption/context predicates already preserve this distinction.",
      code_or_subject_changes:0},
    execution:{python_helper:0,original_observer:0,binary_acquisition:0,source_provider_type:0,original_endpoint:0,archive:0,ref:0}};
}