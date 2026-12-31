function checkCarrierImport(X,H){
const C=[],eq=(n,a,b)=>C.push({name:n,pass:H.equal(a,b)}),ok=(n,b)=>C.push({name:n,pass:!!b}),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const parts=t=>{const m=[...t.matchAll(/^(?:def|class) (\w+)/gm)];return Object.fromEntries(m.map((v,i)=>[v[1],t.slice(v.index,m[i+1]?.index??t.length)]));};
const d=X.descriptor,r=X.helper,p=parts(r),old=parts(X.parent);
eq("Helper identity",H.textPin(r),X.helper_pin);eq("Parent identity",H.textPin(X.parent),X.parent_pin);eq("Descriptor identity",H.textPin(X.descriptor_raw),X.descriptor_pin);
for(const name of X.literal_names)eq("Literal inherited "+name,p[name],old[name]);
eq("Sole donor counter addition",p.download_exact_donor.replace('    record_request("artifact_redirect_requests")\n',""),old.download_exact_donor);
eq("Exact artifact IDs",d.allowed_artifacts,[18347819412,18348108675,18355108777]);
eq("Exact counts",d.counts,{providers:3,objects:3,object_bytes:469792,source_bytes:16649,outer_archive_bytes:182972,original_named_audits:10,new_full_public_type_credit:0});
eq("Unique text allowlist",new Set(d.text_pins.map(p=>p.git_blob)).size,24);
for(const q of d.text_pins)eq("Saved immutable text "+q.git_blob,H.textPin(X.texts[q.git_blob]),pin(q));
ok("Literal selected descriptor",r.includes("DESCRIPTOR_PIN = "+JSON.stringify(X.descriptor_pin)));
ok("No process or autorun",!/(?:^if __name__|\bsubprocess\b|\bPopen\b|os\.system|\bexec\s*\(|\beval\s*\()/m.test(r));
const predicates=[
["sole operational entry",p.restore_rank_carriers.includes("if _STARTED:")&&p.restore_rank_carriers.includes("_STARTED = True")],
["three metadata allowlist",p.api.includes("artifact not in ARTIFACT_IDS")&&p.api.includes("artifact in _METADATA_IDS")],
["no auth on download",p.download_public.includes("auth=False")],
["counter before redirect",p.download_exact_donor.indexOf('record_request("artifact_redirect_requests")')<p.download_exact_donor.indexOf("build_opener")],
["checksum before acquisition credit",p.download_public.indexOf("check_file(")<p.download_public.indexOf('record_request("new_external_archive_acquisitions")')],
["single exact ZIP member",p.verified_compile_archive.includes("len(entries) != 1")&&p.verified_compile_archive.includes('entries[0].filename != donor["inner_archive_member_suffix"]')],
["bounded gzip read",p.verified_compile_archive.includes('packed.read(provider["max_uncompressed_tar_bytes"] + 1)')],
["five unique TAR members",p.verified_compile_archive.includes("len({m.name for m in entries}) != 5")],
["all member hashes",p.verified_compile_archive.includes("checked(data, expected[member.name]")],
["no filesystem extraction",!r.includes("extractall(")&&!r.includes(".extract(")],
["no existing overwrite",p.restore_rank_carriers.includes('module in ready or module_path(module, ".lean").exists() or module_path(module, ".olean").exists()')],
["new objects retained",p.restore_rank_carriers.includes('EVIDENCE / "objects"')],
["new objects full cloud required",p.restore_rank_carriers.includes('"new_object_cloud_bytes_must_be_emitted": True')],
["failure counter preservation",p.restore_rank_carriers.includes("finally:")&&p.restore_rank_carriers.includes("INCOMPLETE_COPY_ONLY_NO_SOURCE_ENTRY")],
["third adoption literal schema",p.validate_rank_receipt.includes('provider["module"] == MODULES[2]')&&p.validate_rank_receipt.includes('accepted["inline_axiom_audit"] != receipt["inline_axiom_audit"]')]
];for(const [n,v]of predicates)ok(n,v);
for(const k of ["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","official_checker_invocations","existing_guard_1_through_21_endpoint_rereads","new_full_public_type_credit"])ok("Zero "+k,r.includes('"'+k+'": 0'));
let f=X.parent;for(const [i,o]of X.inverse.operations.entries()){eq("Forward "+i,f.slice(o.offset,o.offset+o.before.length),o.before);f=f.slice(0,o.offset)+o.after+f.slice(o.offset+o.before.length);}eq("Whole forward",f,r);
let b=r;for(const [i,o]of [...X.inverse.operations].reverse().entries()){eq("Reverse "+i,b.slice(o.offset,o.offset+o.after.length),o.after);b=b.slice(0,o.offset)+o.before+b.slice(o.offset+o.after.length);}eq("Whole reverse",b,X.parent);
function audit(s,names){const reports=[];for(const m of (s.stdout+"\n"+s.stderr).matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs))reports.push({name:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)});return{passed:s.exit_code===0&&!s.wall_timeout&&H.equal(reports.map(x=>x.name),names)&&reports.every(x=>x.axioms.every(a=>d.allowed_axioms.includes(a))),reports,expected:names};}
for(let i=0;i<3;i++){
 const q=d.providers[i],s=X.receipts[i],c=X.compiles[i];let a=X.adoptions[i];for(const k of q.adoption_locator)a=a[k];
 eq("Qualification digest "+i,H.textPin(JSON.stringify(canon(a))+"\n"),q.adoption_row_digest);
 for(const k of ["source","object"])eq("Adopted "+k+" "+i,pin(a[k]),pin(q[k]));
 eq("Adopted receipt "+i,pin(a.receipt),pin(q.original_receipt));
 eq("Adopted audits "+i,a.audits,i===2?q.exact_ordered_audit_names:q.recorded_audit_reports);
 if(i===2){eq("Third adopted inline",a.inline_axiom_audit,s.inline_axiom_audit);eq("Third adopted imported",a.imported_axiom_audit,s.imported_axiom_audit);}
 eq("Receipt schema "+i,s.schema,q.original_receipt_schema);eq("Original status "+i,s.status,"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");eq("Verification status "+i,s.verification_status,s.status);
 for(const k of ["source_entry_claim_created","compile_preserved_before_checker","provider_source_objects_unchanged"])eq(k+" "+i,s[k],true);
 for(const k of ["accepted_provider_compiles","accepted_provider_replays"])eq(k+" "+i,s[k],0);
 eq("Original single entry "+i,s.invocations,1);
 for(const [a,b]of [["source","source"],["source_after","source"],["object","object"],["input_manifest","original_manifest"]])eq("Receipt "+a+" "+i,pin(s[a]),pin(q[b]));
 eq("Exact source "+i,H.textPin(s.exact_source_utf8),pin(q.source));
 eq("Literal source imports "+i,[...s.exact_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),q.imports);
 eq("Receipt imports "+i,s.imports,q.imports);eq("Receipt head "+i,s.source_commit,q.original_head);
 eq("Named scope "+i,s.verification_scope,"PUBLIC_THEOREM_AUDITS");eq("Narrow proof scope "+i,s.proof_claim,"EXACT_ORDERED_AUDITED_THEOREMS_ONLY");
 eq("Empty original type names "+i,s.expected_existing_api_type_checks,[]);eq("Empty imported type names "+i,s.imported_api_type_checks.names,[]);
 eq("Named source count "+i,s.expected_public_theorem_audits,q.exact_ordered_audit_names.length);eq("Named imported count "+i,s.expected_imported_axiom_reports,q.exact_ordered_audit_names.length);
 eq("Exact original imported script "+i,H.textPin(s.imported_audit_source_utf8),pin(q.imported_audit_source));
 const e=s.original_entry,eb=e.binding;
 eq("Entry run "+i,String(eb.run_id),String(q.original_run_id));eq("Entry attempt "+i,eb.run_attempt,1);eq("Entry head "+i,eb.head,q.original_head);eq("Entry module "+i,eb.module,q.module);eq("Entry audits "+i,eb.ordered_audits,q.exact_ordered_audit_names);eq("Entry readback "+i,e.readback_complete,true);eq("Entry runner write absent "+i,e.repository_write_by_runner,false);
 eq("Entry source "+i,pin(eb.source),pin(q.source));eq("Entry identity "+i,pin(e.binding_identity),pin(q.original_binding));
 eq("Direct supplier list "+i,e.resolved_project_providers_before_entry.map(x=>({module:x.module,source:x.source,object:x.object})),q.original_direct_providers);
 eq("Direct supplier names "+i,q.original_direct_providers.map(x=>x.module).sort(),q.imports.filter(x=>x.startsWith("P196.")).sort());
 for(const dep of q.original_direct_providers){const u=X.union.rows.find(x=>x.module===dep.module);ok("Supplier present "+dep.module,!!u);if(u)for(const k of ["source","object"])eq("Supplier "+k+" "+dep.module,pin(u[k]),pin(dep[k]));}
 for(const k of ["runtime_integrity_before","runtime_integrity_after"]){eq("Runtime record "+i+k,s[k],q.original_runtime);eq("Runtime status "+i+k,s[k].status,"EXACT");eq("Standard count "+i+k,s[k].standard_object_count,1471);eq("Standard catalogue "+i+k,s[k].standard_catalog,d.standard_object_catalog);eq("Official Lean "+i+k,s[k].lean_sha256,d.official_runtime.executable.sha256);}
 eq("Three native stages "+i,Object.keys(s.stages).sort(),["compile","official_checker","imported_axiom_audit"].sort());
 for(const [n,v]of Object.entries(s.stages)){eq("Exit "+i+n,v.exit_code,0);eq("Timeout "+i+n,v.wall_timeout,false);eq("Collected "+i+n,v.status,"COLLECTED");eq("Process recorded "+i+n,v.process_created,true);for(const k of ["stdout","stderr"])eq("Stream "+i+n+k,H.textPin(v[k]),pin(v[k+"_identity"]));}
 ok("Original checker module "+i,s.stages.official_checker.stdout.includes("replaying "+q.module));
 for(const [k,n,reports]of [["inline_axiom_audit","compile",q.recorded_audit_reports],["imported_axiom_audit","imported_axiom_audit",q.recorded_imported_audit_reports]]){const actual=audit(s.stages[n],q.exact_ordered_audit_names);eq("Audit "+i+k,actual,s[k]);eq("Reports "+i+k,actual.reports,reports);ok("Clean "+i+k,actual.passed);}
 const carrier=s.compile_carrier,donor=q.compile_artifact;
 for(const k of ["artifact_id","artifact_name","head","outer_archive"])eq("Donor "+i+k,carrier[k],donor[k]);
 eq("Donor run "+i,String(carrier.run),String(donor.run));eq("Immutable carrier "+i,carrier.immutable_overwrite,false);eq("Inner "+i,carrier.package,donor.inner_archive);eq("Inner member "+i,carrier.package_member,donor.inner_archive_member_suffix);
 eq("Compile schema "+i,c.schema,s.schema);eq("Compile-only status "+i,c.status,"COMPILE_COLLECTED_AWAITING_CHECKS");eq("Compile count "+i,c.invocations,1);eq("Compile imports "+i,c.imports,q.imports);eq("Compile head "+i,c.source_commit,q.original_head);
 for(const [a,b]of [["source","source"],["source_after","source"],["object","object"],["input_manifest","original_manifest"]])eq("Compile "+i+a,pin(c[a]),pin(q[b]));
 eq("Whole compile-stage receipt "+i,c.stages.compile,s.stages.compile);eq("Original compile audit "+i,c.inline_axiom_audit,audit(s.stages.compile,q.exact_ordered_audit_names));eq("Compile runtime "+i,c.runtime_integrity_before,s.runtime_integrity_before);eq("Compile source "+i,H.textPin(c.exact_source_utf8),pin(q.source));
 eq("Compile receipt member pin "+i,q.members.find(m=>m.path==="compile_receipt.json").identity,q.original_compile_receipt);
 eq("Five members "+i,q.members.length,5);eq("Unique five members "+i,new Set(q.members.map(x=>x.path)).size,5);
}
return{schema:"P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_STATIC_CHECKS_V1",comparisons:C.length,findings:C.filter(x=>!x.pass).length,checks:C,execution:{python:0,archives:0,providers:0,sources:0,types:0,original_endpoints:0}};
}
