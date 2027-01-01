function checkSaved49Component(X,H){
const checks=[];const ok=(name,test)=>checks.push({name,pass:!!test}),eq=H.equal;
const d=X.descriptor,a=X.adoption,b=X.batch,k=X.cache,c=X.custody,v=X.inventory,r=X.runtime,m=X.manifest,f=X.interface,iv=X.inverse;
const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(z=>[z,canonical(x[z])]))):x;
const digest=x=>H.textPin(JSON.stringify(canonical(x))+"\n"),json=p=>JSON.parse(X.texts[p.git_blob].raw);
const text=p=>X.texts[p.git_blob].raw;
const imports=t=>[...t.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
const reports=t=>[...t.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));
ok("helper exact whole identity",eq(H.textPin(X.helper),X.helperPin));
ok("descriptor exact whole identity",eq(H.textPin(X.descriptorRaw),X.descriptorPin));
ok("two complete additions",iv.entries.length===2);
ok("literal donor retained",iv.parent_helper_complete_utf8===X.donor&&eq(H.textPin(X.donor),iv.parent_helper));
for(const [j,e]of iv.entries.entries()){
 ok("addition"+j+" empty predecessor",e.before_utf8===""&&eq(e.before,H.textPin("")));
 ok("addition"+j+" whole after",e.after_utf8===(j===0?X.helper:X.descriptorRaw)&&eq(e.after,H.textPin(e.after_utf8)));
 ok("addition"+j+" no old replacement",e.operation==="ADD_NEW_FILE_KEEP_OLD_HELPERS_LITERAL");
}
for(const [name,pin]of Object.entries(d.parent_saved47.manifest_bindings)){
 ok("inherited "+name+" exact",eq(pin,m[name])&&eq(pin,X.api.parent.unchanged47_components[name]));
}
ok("old47 exact object sum",b.restored_original_cache.length===47&&b.restored_original_cache.reduce((s,x)=>s+x.object.bytes,0)===34252224);
ok("old47 original rows literal",eq(b.restored_original_cache,k.restored_rows));
ok("original manifest whole identity",eq(H.textPin(X.manifestRaw),d.original_manifest));
ok("current descriptor schema",d.schema==="P196_GUARD31_ADOPTED_GUARD30_TWO_OBJECT_DESCRIPTOR_V1");
ok("actual adoption schema/status",a.schema==="P196_GUARD30_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&a.status==="VERIFIED_ORIGINAL_PARTITION_TWO_SOURCE_AND_TYPE_ADMISSIONS");
ok("actual observer authority",eq(a.observer_result,d.authorities.observation)&&eq(a.observer_peer,d.authorities.observer_peer)&&a.comparisons===1448&&eq(a.findings,[]));
ok("actual mixed partition",a.source_and_type_admissions.length===2&&a.rejected_sources.length===2&&a.consumed.length===4&&a.uninvoked.length===10);
ok("consumed exact",eq(a.consumed,d.original_partition.consumed));
ok("uninvoked exact",eq(a.uninvoked.map(x=>x.source),d.original_partition.uninvoked_sources));
ok("admission bytes and count",a.original_provider_count===47&&a.provider_count_after_admission===49&&a.new_original_object_bytes===536560);
ok("admission no replay",a.provider_recompilations===0&&a.new_external_archive_acquisitions===0);
for(const [name,value]of Object.entries({custody:a.custody,inventory:a.inventory}))ok("adoption "+name+" pin",eq(value,d.authorities[name]));
ok("custody schema/status",c.schema==="P196_GUARD30_ROOT_ORIGINAL_CUSTODY_V1"&&c.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION");
for(const name of ["inventory","batch","cache"])ok("custody "+name+" pin",eq(c[name],d.authorities[name]));
ok("custody original manifest",eq(c.manifest,d.original_manifest));
ok("original run identity",c.run_id===a.origin.run_id&&c.run_id===b.run_id&&c.job_id===a.origin.job_id&&c.activation_commit===a.origin.activation_commit&&c.activation_commit===b.head&&c.attempt===a.origin.attempt&&b.attempt===1);
ok("custody complete",c.root_authenticated_original_custody===true&&c.complete_output_inventory===true);
for(const name of ["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"])ok("custody zero "+name,c.execution_facts[name]===0);
ok("inventory exact counts",eq(v.counts,{files:228,chunks:477,raw_bytes:10918042,binary_files:13})&&v.published_unique_blobs===207&&v.files.length===228);
ok("original batch/cache schemas",b.schema==="P196_ORIGINAL_GUARD30_COMPLETE_BATCH_V1"&&k.schema==="P196_ORIGINAL_GUARD30_FRESH_CACHE_V1");
ok("original results",eq(b.results.map(x=>x.index),[0,1,2,3])&&eq(b.results.map(x=>x.status),["PASS","PASS","REJECTED","REJECTED"]));
ok("ten explicit uninvoked",eq(b.uninvoked.map(x=>x.index),Array.from({length:10},(_,i)=>i+4))&&eq(b.uninvoked.map(x=>x.source),d.original_partition.uninvoked_sources));
ok("original entry counts",b.source_compiler_invocations===4&&b.new_guard_source_compiler_invocations===4&&b.imported_type_audit_compiler_invocations===2&&b.restored_provider_compiler_invocations===0&&b.dependency_cache_compiler_invocations===0);
for(const name of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"])ok("batch/cache no "+name,b[name]===0&&k[name]===0);
for(const name of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","saved_affine_snapshot"])ok("historical snapshot "+name,eq(b[name],k[name])&&eq(b[name],m[name]));
ok("same official runtime",eq(r.archive,m.runtime.archive)&&eq(r.executable,m.runtime.executable)&&eq(r.hydration_receipt,m.runtime.hydration_pin)&&r.version_from_original===m.runtime.version&&r.version_probe_invocations===0);
const members=new Map(v.files.map(x=>[x.path,x.pin]));ok("all228 unique members",members.size===228);
for(const [path,key]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])ok(path+" identity",eq(members.get(path),d.authorities[key]));
const ready=new Set(b.restored_original_cache.map(x=>x.module));const expected=[];

ok("two added modules in original order",eq(d.providers.map(p=>p.module),["P196.CarrySwitchOriginalProfileSuccessor","P196.CarrySwitchOriginalPhysicalPeriodicity"]));
ok("two original targets",d.original_targets.length===2&&eq(d.original_targets,m.build_order.slice(0,2)));
for(const [j,p]of d.providers.entries()){
 const q=a.source_and_type_admissions[j],ev=p.evidence;
 ok(p.module+" indices",p.index===47+j&&p.original_index===j);
 ok(p.module+" original whole row digest",eq(digest(q),p.qualification.whole_row_digest)&&eq(p.qualification.path,["source_and_type_admissions",j])&&eq(p.qualification.document,d.authorities.adoption));
 for(const n of ["module","source","object","driver"])ok(p.module+" admission "+n,eq(q[n],p[n]));
 ok(p.module+" original scope",q.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&p.public_type_count===[9,6][j]&&q.public_types===p.public_type_count&&p.ordered_audits.length===[4,5][j]&&eq(q.ordered_source_audits,p.ordered_audits)&&eq(q.ordered_type_audits,p.ordered_audits));
 ok(p.module+" no current credit/acquisition",p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
 ok(p.module+" exact original evidence",eq(q.evidence,ev)&&eq(q.object_member,p.original_object_member));
 ok(p.module+" dependency ready",!ready.has(p.module)&&p.imports.every(n=>ready.has(n)));
 ready.add(p.module);
 for(const x of p.original_members)ok(p.module+" member "+x.path,eq(members.get(x.path),x.pin));
 const consumed=json(ev.consumed),started=json(ev.started),sr=json(ev.source_receipt),qr=json(ev.qualified_receipt),tr=json(ev.type_receipt),te=json(ev.type_entry);
 ok(p.module+" consumed before entry",eq(consumed.target,d.original_targets[j])&&consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&consumed.unknown_outcome_requires_preservation===true);
 ok(p.module+" actual process entry",started.module===p.module&&eq(started.source,p.source)&&started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0&&started.pid>0);
 ok(p.module+" qualified original exact",eq(qr,b.results[j])&&eq(qr.original,sr)&&eq(qr.imported_type_audit,tr)&&qr.status==="PASS"&&qr.usable_fresh_object===true);
 ok(p.module+" original source PASS",sr.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&sr.status==="PASS"&&sr.exit_code===0&&eq(sr.source,p.source)&&eq(sr.candidate_object,p.object)&&sr.adoptable_object===true);
 ok(p.module+" original source one entry",sr.original_invocations===1&&sr.new_guard_source_compiler_invocations===1&&sr.dependency_cache_compiler_invocations===0&&sr.historical_object_reused===false&&eq(sr.limits,m.limits));
 ok(p.module+" exact type PASS",tr.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&tr.status==="PASS"&&tr.exit_code===0&&eq(tr.source,p.driver)&&tr.public_type_count===p.public_type_count&&tr.structure_field_count===0&&eq(tr,b.imported_type_audit_results[j]));
 ok(p.module+" type entry and no replay",te.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&eq(te.source,p.driver)&&eq(te.command,tr.command)&&eq(te.limits,m.limits)&&eq(tr.limits,m.limits)&&te.automatic_retry_allowed===false&&tr.accepted_provider_source_invocations===0&&tr.original_subject_proof_recompilations===0);
 ok(p.module+" exact source imports",eq(imports(text(p.source)),p.imports));
 ok(p.module+" exact driver imports",eq(imports(text(p.driver)),[p.module]));
 ok(p.module+" original target identities",eq(p.source,d.original_targets[j].source)&&eq(p.driver,d.original_targets[j].public_type_audit.source)&&d.original_targets[j].public_type_count===p.public_type_count);
 for(const [label,receipt]of [["source",sr],["type",tr]]){
  for(const stream of ["stdout","stderr"]){const raw=text(ev[label+"_"+stream]),pin=H.textPin(raw);ok(p.module+" "+label+" "+stream+" whole original bytes",pin.bytes===receipt[stream].bytes&&pin.sha256===receipt[stream].sha256&&(!receipt[stream].git_blob||pin.git_blob===receipt[stream].git_blob));}
  const raw=text(ev[label+"_stdout"])+text(ev[label+"_stderr"]),rows=reports(raw);
  ok(p.module+" "+label+" exact audit reports",eq(rows,receipt.printed_axioms)&&eq(rows.map(x=>x.declaration),p.ordered_audits));
  ok(p.module+" "+label+" clean original axioms",!raw.includes("sorryAx")&&rows.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));
 }
 ok(p.module+" full emitted path",p.retained_path==="saved_guard30/"+p.module.split(".").at(-1)+".olean"&&p.cloud_bytes==="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION");
 expected.push({index:47+j,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,original_public_types:p.public_type_count,original_ordered_audits:p.ordered_audits,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:{path:p.retained_path,pin:p.object},new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0});
}
ok("49 ready nodes",ready.size===49);
ok("full two-copy result records",eq(f.result.expected.copies,expected));
ok("exact retention in interface",eq(f.manifest_bindings.adopted_guard30_retention,d.providers.map(p=>({path:p.retained_path,pin:p.object})))&&eq(f.result.expected.retained_and_fully_emitted,f.manifest_bindings.adopted_guard30_retention));
ok("current original30 snapshot",eq(f.manifest_bindings.guard30_consumption_snapshot,d.authorities));
ok("counts and resulting sum",eq(f.counts,d.counts)&&eq(f.result.expected.counts,d.counts)&&d.counts.added_object_bytes===d.providers.reduce((s,p)=>s+p.object.bytes,0)&&d.counts.total_object_bytes===34252224+d.counts.added_object_bytes&&d.counts.total_qualified_objects===49&&d.counts.original_full_public_types_retained===15&&d.counts.original_ordered_source_audits_retained===9&&d.counts.new_full_public_type_credit===0);
ok("unchanged38 omission scope",f.output_carriers.omission_scope==="UNCHANGED_PRIOR38_ONLY"&&d.parent_saved47.omission_count===38);
ok("result schema and path",f.result.path==="RESTORED_ADOPTED_GUARD30.json"&&f.result.schema==="P196_GUARD31_ADOPTED_GUARD30_COPY_RESULT_V1"&&f.result.expected.status==="COMPLETE_EXACT_COPY_ONLY");

const required=[
 'all(m[name]==value for name,value in parent.items())',
 'b["restored_original_cache"]==k["restored_rows"]==restored',
 'p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"])',
 'digest(q)==p["qualification"]["whole_row_digest"]',
 'qualified==b["results"][j]',
 'audit==b["imported_type_audit_results"][j]',
 'p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST',
 'require(not dest.exists(),"Never replace an installed provider")',
 'with path.open("xb") as stream:',
 'stream.write(obj);stream.flush();os.fsync(stream.fileno())',
 'path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")',
 'p["retained_path"] in EMITTED_CLOUD_FILES and',
 'p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES',
 'ready[p["module"]]={"source":p["source"],"object":p["object"],"index":47+j,',
 'save(OUT/"RESTORED_ADOPTED_GUARD30.json",result)'
];
for(const s of required)ok("literal guard "+s,X.helper.includes(s));
ok("ready only after full byte emission",X.helper.indexOf('p["retained_path"] in EMITTED_CLOUD_FILES')<X.helper.indexOf('ready[p["module"]]={"source"'));
ok("new component has no compiler/archive/process call",!/(?:subprocess\.|Popen\(|os\.system\(|invoke_original_guard\(|import_type_audit\(|download\(|urlopen\(|exec\(|eval\()/u.test(X.helper));
ok("new helper is a single additive entry",eq([...X.helper.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(x=>x[1]),["restore_adopted_guard30"]));
for(const item of Object.values(X.texts))ok("text carrier "+item.pin.git_blob,eq(H.textPin(item.raw),item.pin));

ok("API current helper/descriptor",eq(X.api.subject.helper,X.helperPin)&&eq(X.api.subject.descriptor,X.descriptorPin));
ok("API current interface/inverse",eq(X.api.interface,X.interfacePin)&&eq(X.api.whole_addition_inverse,X.inversePin));
ok("API exact counts",eq(X.api.counts,d.counts));
ok("API exact inherited components",eq(X.api.parent.unchanged47_components,d.parent_saved47.manifest_bindings));
ok("API original adoption",eq(X.api.parent.closed_original30_adoption,d.authorities.adoption));
ok("API recorded zero actions",Object.values(X.api.execution).every(x=>x===0));
for(const [j,p]of d.providers.entries()){
 const z=X.api.provider_contracts[j];
 for(const name of ["index","original_index","module","source","object","driver","imports","qualification","retained_path","original_object_member","evidence"])ok("API provider"+j+" "+name,eq(z[name],p[name]));
 ok("API provider"+j+" original scope",z.original_public_types===p.public_type_count&&eq(z.original_ordered_audits,p.ordered_audits));
}
for(const e of X.deliveryMap.entries)ok("author delivery "+e.path,eq(H.textPin(X.deliveryTexts[e.pin.git_blob].raw),e.pin));
ok("author INDEX API identity",eq(X.authorIndex.api,X.apiPin));
ok("author INDEX manifest leaves",eq(X.authorIndex.files,X.deliveryMap.entries.filter(e=>!e.path.endsWith("/INDEX.json"))));
return{schema:"P196_SAVED49_DISTINCT_COMPONENT_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{static_javascript_comparisons_only:true,python_helper:0,binary_copies:0,source_provider_type:0,original_endpoints:0,archive:0,refs:0}};
}
