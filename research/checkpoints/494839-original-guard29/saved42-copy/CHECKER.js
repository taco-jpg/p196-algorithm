function checkSaved42(x,H){
const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=(a,b)=>H.equal(a,b);
let f=x.before;for(const[o,n]of x.inverse.operations.map((o,n)=>[o,n])){ck("forward "+n,f.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);ck("offset "+n,H.utf8(f.slice(0,o.offset_utf16)).length===o.offset_utf8);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}ck("whole forward",f===x.after);for(const[o,n]of x.inverse.operations.slice().reverse().map((o,n)=>[o,n])){ck("reverse "+n,f.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);f=f.slice(0,o.offset_utf16)+o.before+f.slice(o.offset_utf16+o.after.length);}ck("whole reverse",f===x.before);
const d=x.descriptor,p=d.provider,a=x.adoption,c=x.custody,i=x.inventory,b=x.batch,k=x.cache,q=a.source_and_type_admissions[0],m=x.manifest;
const canon=z=>Array.isArray(z)?z.map(canon):z&&typeof z==="object"?Object.fromEntries(Object.keys(z).sort().map(k=>[k,canon(z[k])])):z;
ck("row digest",eq(H.textPin(JSON.stringify(canon(q))+"\n"),p.qualification.whole_row_digest));
for(const n of ["module","source","object","driver"])ck("admitted "+n,eq(p[n],q[n]));
for(const n of ["custody","inventory","observer_peer"])ck("authority "+n,eq(a[n],d.authorities[n]));
ck("observer result",eq(a.observer_result,d.authorities.observation));
ck("adoption status",a.schema==="P196_ORIGINAL_GUARD28_ROOT_ADOPTION_V1"&&a.status==="EXACT_ORIGINAL_PARTITION_ADOPTED"&&a.comparisons===980&&a.findings.length===0);
ck("partition",a.source_and_type_admissions.length===1&&a.rejected_sources.length===1&&a.consumed.length===2&&a.uninvoked.length===4);
ck("consumed exact",eq(a.consumed,d.original_partition.consumed));ck("uninvoked exact",eq(a.uninvoked.map(r=>r.source),d.original_partition.uninvoked_sources));
ck("scope counts",a.original_provider_count===41&&a.provider_count_after_admission===42&&q.public_types===18&&p.public_type_count===18&&p.ordered_audits.length===4);
ck("audit order",eq(q.ordered_source_audits,p.ordered_audits)&&eq(q.ordered_type_audits,p.ordered_audits));
ck("root custody",c.schema==="P196_ORIGINAL_GUARD28_ROOT_CUSTODY_V1"&&c.original_run.run_id===q.original_run.run_id&&c.original_run.job_id===q.original_run.job_id&&c.original_run.head===q.original_run.head&&c.original_run.attempt===1&&c.original_run.conclusion==="failure");
ck("inventory counts",eq(i.counts,{files:149,chunks:290,raw_bytes:6848306,binary_files:5})&&i.published_unique_blobs===138&&i.files.length===149);
ck("batch schema",b.schema==="P196_ORIGINAL_GUARD28_COMPLETE_BATCH_V1"&&k.schema==="P196_ORIGINAL_GUARD28_FRESH_CACHE_V1");
ck("41 literal prior rows",eq(b.restored_original_cache,k.restored_rows)&&k.restored_rows.length===41&&k.restored_rows.reduce((n,r)=>n+r.object.bytes,0)===31745776);
ck("new object only",eq(k.verified_new_guard_objects,[{module:p.module,fresh:{source:p.source,object:p.object,index:0,origin:"ORIGINAL_GUARD28_SOURCE_BUILD"}}]));
ck("actual result partition",eq(b.results.map(r=>r.status),["PASS","REJECTED"])&&eq(b.uninvoked.map(r=>r.index),[2,3,4,5]));
ck("source entry counts",b.source_compiler_invocations===2&&b.new_guard_source_compiler_invocations===2&&b.imported_type_audit_compiler_invocations===1);
for(const n of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"])ck("no replay "+n,b[n]===0&&k[n]===0);
for(const n of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot"])ck("literal snapshot "+n,eq(b[n],m[n])&&eq(k[n],m[n]));
ck("manifest target",eq(d.original_target,m.build_order[0])&&eq(d.original_manifest,b.manifest));
for(const r of p.original_members)ck("original member "+r.path,eq(i.files.find(t=>t.path===r.path)?.pin,r.pin));
for(const[n,pin]of Object.entries(p.evidence))ck("evidence identity "+n,eq(H.textPin(x.evidence[n]),pin));
const s=JSON.parse(x.evidence.source_receipt),t=JSON.parse(x.evidence.type_receipt),qualified=JSON.parse(x.evidence.qualified_receipt),entry=JSON.parse(x.evidence.type_entry),consumed=JSON.parse(x.evidence.consumed);
ck("whole qualified receipt",eq(qualified,b.results[0])&&qualified.status==="PASS"&&qualified.usable_fresh_object===true&&eq(qualified.original,s)&&eq(qualified.imported_type_audit,t));
ck("source PASS",s.status==="PASS"&&s.exit_code===0&&s.adoptable_object===true&&eq(s.source,p.source)&&eq(s.candidate_object,p.object));
ck("type PASS",t.status==="PASS"&&t.exit_code===0&&t.public_type_count===18&&t.structure_field_count===0&&eq(t.source,p.driver)&&eq(t,b.imported_type_audit_results[0]));
ck("consumption and audit entry",eq(consumed.target,d.original_target)&&consumed.reentry_allowed===false&&entry.automatic_retry_allowed===false&&eq(entry.source,p.driver)&&eq(entry.command,t.command));
for(const[label,r]of [["source",s],["type",t]])for(const stream of ["stdout","stderr"]){const raw=x.evidence[label+"_"+stream],pin=H.textPin(raw);ck("stream "+label+" "+stream,pin.bytes===r[stream].bytes&&pin.sha256===r[stream].sha256);}
ck("full object emission",p.retained_path==="saved_guard28/CarrySwitchPhysicalProfileSuccessor.olean"&&p.cloud_bytes==="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION"&&x.after.includes('p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST'));
ck("correct final totals",d.counts.combined_objects===42&&d.counts.combined_object_bytes===32173088&&d.counts.combined_saved_payload_bytes===22873465&&d.counts.omitted_parent_payloads===38&&d.counts.fully_emitted_saved_object_bytes===2495648);
ck("no executable build or archive path",!(/subprocess|Popen|urlopen|requests\./.test(x.after)));
return{schema:"P196_GUARD29_SAVED42_STATIC_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.ok),checks,execution:{python:0,helper:0,source:0,provider:0,types:0,endpoints:0}};
}