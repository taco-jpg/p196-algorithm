function bindTenRowActualAcceptance(context,contextIdentity,rootIntakeReviews,originalByteIntakes,originalFullIntakes){
const plan=JSON.parse(load("p196_query13_plan03_text"));
const hash=eval("("+load("p196_hash_utf8_function")+")");
const req=(b,m)=>{if(!b)throw Error(m);};
req(context.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","compiler binding");
req(context.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","checker binding");
const entries=plan.prerequisite_gate.sources.map(s=>{
const c=context.modules[s.module];req(!!c,"unaccepted module "+s.module);
const p=c.provenance;req(!!p,"no original provenance "+s.module);
req(c.source_sha256===s.source_sha256&&c.source_bytes===s.source_bytes&&p.source_blob===s.source_blob,"exact source "+s.module);
req(p.build_exit_code===0&&p.replay_exit_code===0&&p.endpoint_audit_exit_code===0&&p.strict_object_and_replayed_object_identical===true,"original three stages "+s.module);
req(p.object_bytes_locally_rehashed===true&&p.local_byte_intake?.blob,"original object byte intake reference "+s.module);
const byteRecords=originalByteIntakes.filter(r=>r.identity.blob===p.local_byte_intake.blob);
req(byteRecords.length===1,"one original byte intake "+s.module);
const br=byteRecords[0],bh=hash(br.raw);
req(bh.sha256===br.identity.sha256&&bh.bytes===br.identity.bytes&&
br.identity.sha256===p.local_byte_intake.sha256&&br.identity.bytes===p.local_byte_intake.bytes,"hash-bound byte intake "+s.module);
const bd=JSON.parse(br.raw);
if(bd.schema==="p196-original-published-object-byte-intake.v1"){
req(bd.schema==="p196-original-published-object-byte-intake.v1"&&bd.status==="PASS"&&
bd.source_commit===p.source_commit&&bd.receipt_commit===p.receipt_commit&&bd.run_id===p.run_id&&
bd.invocations===1&&bd.compiler_invocations===0&&bd.checker_invocations===0&&
bd.dependency_decodes===0&&bd.query_invocations===0,"original byte intake disposition "+s.module);
const be=bd.entries.filter(e=>e.module===s.module);
req(be.length===1&&be[0].pass===true&&be[0].source_sha256===s.source_sha256&&
be[0].source_bytes===s.source_bytes&&be[0].object_sha256===c.object_sha256&&
be[0].object_bytes===c.object_bytes&&be[0].original_encoded_blob===p.encoded_object_blob,
"same original source/object bytes "+s.module);
}else if(bd.schema==="p196-literal12-original-object-byte-intake-v1"){
req(s.module==="P196.UniformSixRelaxationProbe.TwoEightWordsProductCycle"&&
br.identity.blob==="d8a4012de03ccfb2eb50de324434572e047973c0"&&
br.identity.sha256==="a83f7a899d307d2b075fe645ce221ad27d9501b8d590fa4b4208bcb07f9dafaf"&&br.identity.bytes===4127&&
p.source_commit==="4d463e930b4a3f1bf5bef21a8d86d66f63f7c46c"&&
p.receipt_commit==="89900810220d63aa696ffb60c3ad8f143627e639"&&p.run_id===51717097030&&
s.source_blob==="e9ae2dd677cdc21f84306783b28682cdfca7b19f"&&
c.object_sha256==="3ef455f9a63c4f6fdff1a3b08238157db03a9cc9fae80ab419600a4f69e25baf"&&
p.encoded_object_blob==="701eddb2d1eca8e1bcad03fc61eeafeb32f17f33",
"exact known literal12 original lineage");
req(bd.status==="PASS"&&bd.all_pass===true&&Array.isArray(bd.checks)&&
bd.checks.length===14&&bd.checks.every(x=>x.pass===true)&&
bd.decoded_original_objects===1&&bd.old_accepted_objects_decoded===0&&
bd.compiler_calls===0&&bd.checker_calls===0&&bd.query_calls===0&&
bd.original_receipts_edited===false&&bd.module===s.module&&
bd.source_commit===p.source_commit&&bd.receipt_commit===p.receipt_commit&&bd.run_id===p.run_id,
"original literal12 byte-intake disposition");
const lb=bd.bindings,le=bd.entry;
req(lb.module===s.module&&lb.source_commit===p.source_commit&&
lb.receipt_commit===p.receipt_commit&&lb.run_id===p.run_id&&
lb.attempt===1&&lb.job_id===159874666220&&
lb.source.blob===s.source_blob&&lb.source.sha256===s.source_sha256&&lb.source.bytes===s.source_bytes&&
lb.master.blob===p.master_blob&&lb.master.sha256===p.master_sha256&&
lb.target.blob===p.target_blob&&lb.target.sha256===p.target_sha256&&
lb.sidecar.blob===p.sidecar_blob&&lb.sidecar.sha256===p.sidecar_sha256&&
lb.encoded_object.blob===p.encoded_object_blob&&
lb.encoded_object.sha256===p.encoded_object_sha256&&lb.encoded_object.bytes===p.encoded_object_bytes&&
lb.publication_manifest.blob===p.publication_manifest_blob&&
lb.publication_manifest.sha256===p.publication_manifest_sha256,
"literal12 exact source master target sidecar and publication bindings");
req(le.source_sha256===s.source_sha256&&le.source_bytes===s.source_bytes&&
le.object_sha256===c.object_sha256&&le.object_bytes===c.object_bytes&&
le.encoded_blob===p.encoded_object_blob&&le.encoded_sha256===p.encoded_object_sha256&&
le.encoded_bytes===p.encoded_object_bytes&&le.gzip_sha256===p.gzip_sha256&&le.gzip_bytes===p.gzip_bytes,
"literal12 original source object gzip and encoded bytes");
const fullRecords=originalFullIntakes.filter(r=>r.identity.blob==="bd5f56c3b46923cfb19ee2761dec0023536b6450");
req(fullRecords.length===1,"one exact original full intake for literal12");
const fr=fullRecords[0],fh=hash(fr.raw);
req(fr.identity.sha256==="737e9b6a21704bbdaa8e8a852d1db24352f4505918fa1a99ed7aad52e45bcbc1"&&
fr.identity.bytes===43678&&fh.sha256===fr.identity.sha256&&fh.bytes===fr.identity.bytes,
"hash-bound original literal12 full intake");
const fi=JSON.parse(fr.raw),fm=fi.module_entry,ft=fi.original_target;
const sameIdentity=(x,y)=>!!x&&!!y&&x.blob===y.blob&&x.sha256===y.sha256&&x.bytes===y.bytes;
req(fi.schema==="p196-two-eight-words-literal-complete-intake-v1"&&
fi.status==="ACTUAL_NEW_TARGET_ALL_THREE_STAGES_NINE_AUDITS_AND_ORIGINAL_BYTE_INTAKE_PASS"&&
fi.all_pass===true&&fi.module===s.module&&fi.source_commit===p.source_commit&&
fi.receipt_commit===p.receipt_commit&&fi.run_id===p.run_id&&
fi.original_master_status===p.master_status&&sameIdentity(fi.byte_intake,br.identity)&&
Array.isArray(fi.checks)&&fi.checks.length===68&&fi.checks.every(x=>x.pass===true)&&
Array.isArray(fi.native_byte_checks)&&fi.native_byte_checks.length===14&&
fi.native_byte_checks.every(x=>x.pass===true),
"literal12 original full-intake lineage and completed checks");
req(sameIdentity(fi.original_files["strict-object-verification.json"],lb.master)&&
sameIdentity(fi.original_files["target-0.json"],lb.target)&&
sameIdentity(fi.publication.source,lb.source)&&sameIdentity(fi.publication.sidecar,lb.sidecar)&&
sameIdentity(fi.publication.encoded_object,lb.encoded_object)&&
sameIdentity(fi.publication.manifest,lb.publication_manifest)&&
fm.source_sha256===s.source_sha256&&fm.source_bytes===s.source_bytes&&
fm.object_sha256===c.object_sha256&&fm.object_bytes===c.object_bytes&&
fm.provenance.source_blob===s.source_blob&&sameIdentity(fm.provenance.local_byte_intake,br.identity)&&
ft.status==="passed"&&ft.source_sha256===s.source_sha256&&ft.object_sha256===c.object_sha256&&
ft.build.exit_code===0&&ft.replay.exit_code===0&&ft.endpoint_audit.exit_code===0&&
ft.source_unchanged===true&&ft.object_unchanged===true&&
ft.strict_object_and_replayed_object_identical===true,
"literal12 full original receipt identities and same-object stages");
}else{
req(s.module==="P196.UniformSixRelaxationProbe.FiniteTenRowGapMonitor"&&
bd.schema==="p196.original-new-object-byte-intake.v1"&&bd.status==="PASS",
"recognized original singleton byte intake "+s.module);
req(p.source_commit==="4d731004720ecef6526edc69d289b302250c8c6b"&&
p.receipt_commit==="08a04dc8e155d3e7449555a0c71aa95d96168fd2"&&p.run_id===51721915291&&
s.source_blob==="9cdf4d9d68ce6202d9ce178c3b607afbd7637b43"&&
br.identity.blob==="d82c8d424ebde487a7725fc053dc40408f1d556d",
"exact known singleton original lineage");
req(bd.run_id===p.run_id&&bd.receipt_commit===p.receipt_commit&&
bd.original_master_status===p.master_status&&bd.module===s.module&&
bd.accepted_target_index===0&&bd.failed_target_index===1&&
JSON.stringify(bd.unstarted_target_indices)===JSON.stringify([2,3]),
"original singleton target disposition");
req(bd.new_objects_decoded===1&&bd.old_objects_decoded===0&&
bd.compiler_calls===0&&bd.replay_calls===0&&bd.query_calls===0,
"original singleton one-byte-intake disposition");
req(bd.object_sha256===c.object_sha256&&bd.object_bytes===c.object_bytes&&
bd.encoded_blob===p.encoded_object_blob&&
bd.encoded_sha256===p.encoded_object_sha256&&bd.encoded_bytes===p.encoded_object_bytes&&
bd.gzip_sha256===p.gzip_sha256&&bd.gzip_bytes===p.gzip_bytes,
"singleton exact original object and transport bytes");
const fullRecords=originalFullIntakes.filter(r=>r.identity.blob===p.full_intake?.blob);
req(fullRecords.length===1,"one original full intake for singleton");
const fr=fullRecords[0],fh=hash(fr.raw);
req(fh.sha256===fr.identity.sha256&&fh.bytes===fr.identity.bytes&&
fr.identity.sha256===p.full_intake.sha256&&fr.identity.bytes===p.full_intake.bytes,
"hash-bound original full intake");
const fi=JSON.parse(fr.raw),fa=fi.accepted?.[s.module];
req(fi.source_commit===p.source_commit&&fi.receipt_commit===p.receipt_commit&&
fi.run_id===p.run_id&&fi.master_status===p.master_status&&
fi.byte_intake.blob===br.identity.blob&&fi.byte_intake.sha256===br.identity.sha256&&
fi.byte_intake.bytes===br.identity.bytes&&fi.decoder.sha256===bd.decoder_sha256,
"original full-intake source and singleton-byte binding");
req(fa?.source.blob===s.source_blob&&fa.source.sha256===s.source_sha256&&
fa.source.bytes===s.source_bytes&&fa.object_sha256===c.object_sha256&&
fa.object_bytes===c.object_bytes&&fa.encoded.blob===bd.encoded_blob&&
fa.encoded.sha256===bd.encoded_sha256&&fa.encoded.bytes===bd.encoded_bytes&&
fa.build.exit_code===0&&fa.replay.exit_code===0&&fa.endpoint_audit.exit_code===0&&
fa.strict_object_and_replayed_object_identical===true,
"full original source object stages for singleton");
}
req(["passed","failed"].includes(p.master_status),"preserved master status "+s.module);
req(JSON.stringify(Object.keys(p.axioms).sort())===JSON.stringify(s.endpoints.slice().sort()),"all endpoint names "+s.module);
for(const a of Object.values(p.axioms).flat())req(["propext","Classical.choice","Quot.sound"].includes(a),"unapproved axiom "+s.module);
req(rootIntakeReviews.some(r=>r.source_commit===p.source_commit&&r.receipt_commit===p.receipt_commit&&r.pass===true),"root original intake "+s.module);
return{module:s.module,source_blob:s.source_blob,source_sha256:s.source_sha256,source_bytes:s.source_bytes,status:"passed",strict_exit:p.build_exit_code,replay_exit:p.replay_exit_code,audit_exit:p.endpoint_audit_exit_code,same_object:p.strict_object_and_replayed_object_identical,audited_endpoints:s.endpoints.length,axioms:p.axioms,object_sha256:c.object_sha256,object_bytes:c.object_bytes,source_commit:p.source_commit,receipt_commit:p.receipt_commit,run_id:p.run_id,original_master_status:p.master_status,master_blob:p.master_blob,master_sha256:p.master_sha256,target_blob:p.target_blob,target_receipt_sha256:p.target_sha256,full_intake:p.full_intake,local_byte_intake:p.local_byte_intake,compiler_sha256:context.runtime.compiler_sha256,checker_sha256:context.runtime.checker_sha256};
});
req(entries.length===4&&entries.reduce((n,x)=>n+x.audited_endpoints,0)===25,"4 sources25 actual audits");
return{schema:"p196-query13-original-actual-acceptance-bundle-v1",status:"ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED",entries,context:contextIdentity,root_original_intake_reviews:rootIntakeReviews,query_program:load("p196_query13_program03_identity"),query_plan:load("p196_query13_plan03_identity"),activity:{compiler:0,checker:0,query:0},scope:"Read-only binding of original individually accepted source/object/receipt records. No graph computation or physical realization conclusion."};
}