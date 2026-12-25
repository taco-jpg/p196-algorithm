function bindTenRowActualAcceptance(context,contextIdentity,rootIntakeReviews,originalByteIntakes){
const plan=JSON.parse(load("p196_query13_plan01_text"));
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
req(bd.schema==="p196-original-published-object-byte-intake.v1"&&bd.status==="PASS"&&
bd.source_commit===p.source_commit&&bd.receipt_commit===p.receipt_commit&&bd.run_id===p.run_id&&
bd.invocations===1&&bd.compiler_invocations===0&&bd.checker_invocations===0&&
bd.dependency_decodes===0&&bd.query_invocations===0,"original byte intake disposition "+s.module);
const be=bd.entries.filter(e=>e.module===s.module);
req(be.length===1&&be[0].pass===true&&be[0].source_sha256===s.source_sha256&&
be[0].source_bytes===s.source_bytes&&be[0].object_sha256===c.object_sha256&&
be[0].object_bytes===c.object_bytes&&be[0].original_encoded_blob===p.encoded_object_blob,
"same original source/object bytes "+s.module);
req(["passed","failed"].includes(p.master_status),"preserved master status "+s.module);
req(JSON.stringify(Object.keys(p.axioms).sort())===JSON.stringify(s.endpoints.slice().sort()),"all endpoint names "+s.module);
for(const a of Object.values(p.axioms).flat())req(["propext","Classical.choice","Quot.sound"].includes(a),"unapproved axiom "+s.module);
req(rootIntakeReviews.some(r=>r.source_commit===p.source_commit&&r.receipt_commit===p.receipt_commit&&r.pass===true),"root original intake "+s.module);
return{module:s.module,source_blob:s.source_blob,source_sha256:s.source_sha256,source_bytes:s.source_bytes,status:"passed",strict_exit:p.build_exit_code,replay_exit:p.replay_exit_code,audit_exit:p.endpoint_audit_exit_code,same_object:p.strict_object_and_replayed_object_identical,audited_endpoints:s.endpoints.length,axioms:p.axioms,object_sha256:c.object_sha256,object_bytes:c.object_bytes,source_commit:p.source_commit,receipt_commit:p.receipt_commit,run_id:p.run_id,original_master_status:p.master_status,master_blob:p.master_blob,master_sha256:p.master_sha256,target_blob:p.target_blob,target_receipt_sha256:p.target_sha256,full_intake:p.full_intake,local_byte_intake:p.local_byte_intake,compiler_sha256:context.runtime.compiler_sha256,checker_sha256:context.runtime.checker_sha256};
});
req(entries.length===4&&entries.reduce((n,x)=>n+x.audited_endpoints,0)===25,"4 sources25 actual audits");
return{schema:"p196-query13-original-actual-acceptance-bundle-v1",status:"ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED",entries,context:contextIdentity,root_original_intake_reviews:rootIntakeReviews,query_program:load("p196_query13_program01_identity"),query_plan:load("p196_query13_plan01_identity"),activity:{compiler:0,checker:0,query:0},scope:"Read-only binding of original individually accepted source/object/receipt records. No graph computation or physical realization conclusion."};
}