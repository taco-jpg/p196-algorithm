"use strict";
module.exports=function(I,H){
const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),pair=x=>({bytes:x.bytes,sha256:x.sha256});
const f=Object.fromEntries(I.refs.map(r=>[r.id,r])),J=k=>JSON.parse(f[k].content);
const D=J("descriptor"),B=J("batch"),C=J("file:cases/run-52400079200/CASE.json"),P=C.providers;
const val=J("receivedMeta:VALIDATION.json"),cust=J("receivedMeta:CUSTODY_AT_VERIFICATION.json"),dc=J("received:dependency_context"),ident=J("received:run_identity"),meta=J("originalReturned:ORIGINAL_METADATA.json"),intake=J("originalReturned:INTAKE_RECEIPT.json"),oldMeta=J("receivedMeta:ORIGINAL_METADATA.json"),U=J("priorUnion");
const leaves=Object.fromEntries(I.output_delta.map(x=>[x.path,x.after])),modules=P.map(x=>x.module);
for(const r of I.refs)ck("whole input:"+r.id,eq(H(r.content),pin(r))&&r.returned_git_blob===r.git_blob);
ck("exact 46 additive output leaves",I.output_delta.length===46&&I.output_delta.every(x=>x.before===null&&x.after&&x.path.startsWith("research/checkpoints/serotine95-received-return-frontier-five-original/")));
for(const r of I.refs.filter(x=>x.id.startsWith("received")||["descriptor","batch"].includes(x.id))){const l=leaves[r.path];ck("ordinary output leaf:"+r.id,l?.type==="blob"&&l.mode==="100644"&&l.sha===r.git_blob&&l.size===r.bytes);}
for(const[key,parent]of [["core",D.receiver.head],["descriptor",I.commits.core.sha],["batch",I.commits.descriptor.sha],["retirement",D.receiver.head]])ck("actual parent:"+key,eq(I.commits[key].parents.map(x=>x.sha),[parent]));
ck("actual data core",I.commits.core.sha===D.carrier.commit&&I.commits.core.tree.sha===D.carrier.tree);
ck("literal corrected CASE",f["receivedMeta:CASE.json"].content===f["file:cases/run-52400079200/CASE.json"].content);
ck("five exact modules",D.status==="VERIFIED"&&B.status==="VERIFIED"&&modules.length===5&&new Set(modules).size===5&&eq(D.module_order,modules)&&eq(B.module_order,modules)&&eq(Object.keys(D.providers).sort(),modules.slice().sort()));
ck("thirteen endpoints thirty-eight members fifteen receipts",B.full_endpoint_count===13&&B.selected_module_count===5&&B.selected_member_count===38&&D.selected_member_count===38&&D.original_stage_receipts===15&&B.original_stage_receipts===15&&Object.keys(D.carrier.members).length===38&&P.reduce((n,p)=>n+p.endpoints.length,0)===13);
ck("all complete accepted records",eq(D.accepted_records,P.map(p=>p.accepted_record)));
ck("retained 133-provider union",U.provider_count===133&&U.providers.length===133&&U.order.length===133&&new Set(U.order).size===133);
const prior=Object.fromEntries(U.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
ck("133 unchanged context pairs",Object.keys(dc.dependencies).length===133&&Object.keys(C.expected_old_objects).length===133&&eq(Object.fromEntries(Object.entries(dc.dependencies).map(([k,v])=>[k,v.object])),C.expected_old_objects)&&eq(D.expected_old_objects,C.expected_old_objects)&&eq(Object.fromEntries(Object.entries(dc.dependencies).map(([k,v])=>[k,{source:v.source,object:v.object}])),prior));
ck("no historical native replay",dc.provider_union_count===133&&dc.old_module_count===133&&dc.old_builds===0&&dc.old_replays===0&&dc.new_tool_builds===0&&D.historical_context_provider_count===133);
const known={...prior};
for(const V of P){
const m=V.module;
ck("new module absent from old selection:"+m,!Object.hasOwn(prior,m));
ck("full API:"+m,eq(D.full_public_types[m],V.full_type));
ck("accepted record:"+m,eq(J("received:"+m+"/accepted_record"),V.accepted_record));
ck("standard axioms:"+m,V.endpoints.every(e=>Array.isArray(V.accepted_record.observed_axioms[e])&&V.accepted_record.observed_axioms[e].every(a=>["Classical.choice","Quot.sound","propext"].includes(a))));
ck("source/object/import:"+m,eq(D.providers[m].source,pair(V.source))&&eq(D.providers[m].object,V.object)&&eq(D.providers[m].imports,V.imports));
ck("full source/audit:"+m,eq(H(f["received:"+m+"/source"].content),V.source)&&eq(H(f["received:"+m+"/audit"].content),V.audit));
for(const[i,role]of ["compile_receipt","replay_receipt","audit_receipt"].entries()){
const r=J("received:"+m+"/"+role),rp=H(f["received:"+m+"/"+role].content);
ck("complete original PASS receipt:"+m+"/"+role,eq(r,V.saved_stage_records[i])&&rp.sha256===V.accepted_record.stage_receipts[i].sha256&&r.status==="PASS"&&r.returncode===0&&!r.timed_out&&!r.interrupted&&!r.warning_seen);
}
for(const dep of V.imports)ck("direct full source/object pair:"+m+"<-"+dep,!!known[dep]&&eq(known[dep],V.direct_dependency_pins[dep]));
ck("standalone key unchanged:"+m,D.providers[m].acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&D.providers[m].accepted_key===null&&D.canonical_keys[m]===null);
const o=D.carrier.members[m+"/object"];ck("native object pair:"+m,eq(pair(o),V.object)&&o.bytes<=C.limits.max_object_bytes);
known[m]={source:pair(V.source),object:V.object};
}
let total=0,objects=0;
for(const[role,o]of Object.entries(D.carrier.members)){const l=leaves[o.path];total+=o.bytes;
ck("actual carrier leaf:"+role,o.commit===D.carrier.commit&&l?.type==="blob"&&l.mode==="100644"&&l.sha===o.git_blob&&l.size===o.bytes&&eq(pin(o),val.selected_members[o.original_member]));
if(role.endsWith("/object"))objects++;else ck("whole ordinary member:"+role,eq(H(f["received:"+role].content),pin(o)));
}
ck("five opaque bodies not read",objects===5&&I.refs.every(r=>!r.id.endsWith("/object")));
const shared=Object.values(C.shared_member_paths).reduce((n,name)=>n+val.selected_members[name].bytes,0);
ck("actual selected bytes and caps",total===10020628+shared&&total===10347737&&total<=C.limits.max_selected_total_bytes);
ck("complete validation",val.status==="VERIFIED"&&eq(val.providers,D.providers)&&val.original_stage_receipts===15&&val.selected_member_count===38);
ck("original dependency context hash",H(f["received:dependency_context"].content).sha256===C.dependency_context_sha256&&D.dependency_context_sha256===C.dependency_context_sha256);
ck("full seven-target partial result retained",eq(D.original_partition,C.original_partition)&&eq(val.original_partition,C.original_partition)&&eq(D.original,C.original)&&D.original_source_packet_commit===C.original_source_packet_commit);
ck("original native identity",ident.source_commit===C.original.head&&ident.github_run_id==="52400079200"&&ident.github_run_attempt==="1"&&ident.github_job==="standalone"&&ident.full_cohort_acceptance_present===false&&!ident.canonical_verifier_invoked&&!ident.canonical_ledger_written);
ck("original native terminal metadata",oldMeta.run.id===52400079200&&oldMeta.run.head_sha===C.original.head&&oldMeta.run.run_attempt===1&&oldMeta.run.conclusion==="failure"&&oldMeta.job.id===162085988298&&oldMeta.job.conclusion==="failure");
ck("actual ZIP and inner gzip",oldMeta.artifact.id===18091964947&&oldMeta.artifact.size_in_bytes===C.original.zip_bytes&&oldMeta.artifact.digest==="sha256:"+C.original.zip_sha256&&cust.actual_zip.bytes===C.original.zip_bytes&&cust.actual_zip.sha256===C.original.zip_sha256&&cust.actual_tar_gzip.bytes===C.original.tar_bytes&&cust.actual_tar_gzip.sha256===C.original.tar_sha256);
ck("single verified original archive",cust.original_download_requests===1&&cust.original_bytes_verified&&cust.selected_members_verified&&cust.status==="VERIFIED_UNPUBLISHED"&&D.received_original_requests===1&&B.received_original_requests===1);
ck("current receiver identity",D.receiver.head===I.receiver_head&&D.receiver.run_id===I.receiver_run_id&&D.receiver.run_attempt===1&&D.receiver.job==="receive"&&D.receiver.reviewed_source_commit===I.reviewed_receiver_source);
ck("current completed run and job",meta.run.id===I.receiver_run_id&&meta.run.head_sha===D.receiver.head&&meta.run.event==="push"&&meta.run.run_attempt===1&&meta.run.status==="completed"&&meta.run.conclusion==="success"&&meta.job.id===I.receiver_job_id&&meta.job.status==="completed"&&meta.job.conclusion==="success");
ck("current original spent once",I.original_log_latch==="CLOSED_SPENT1_SAVED_RETIRED"&&intake.original_endpoint_requests===1&&intake.original_log_latch==="CLOSED_SPENT1"&&intake.receiver_result.original_requests===1&&intake.receiver_result.status==="CLOSED_VERIFIED_PUBLISHED");
ck("workflow actually retired",I.retired&&I.retirement_delta.length===4&&I.retirement_delta.filter(x=>x.after===null).length===1&&I.retirement_delta.some(x=>x.path===".github/workflows/research-serotine95-receive-return-frontier-five.yml"&&x.after===null));
ck("old native original and parser remain closed",I.old_native_original_closed&&I.old_native_parser_closed&&intake.old_native_original_and_parser==="CLOSED_SPENT1_UNCHANGED");
ck("no native or ref mutation in receiving",D.native_processes===0&&D.accepted_proof_processes===0&&D.ref_mutations===0&&B.native_processes===0&&B.accepted_proof_processes===0&&B.ref_mutations===0);
ck("exact133to138 append",I.prior_count===133&&Object.keys(known).length===138&&P.length===5);
return{schema:"p196-root95-five-object-admission-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,ordinary_reference_count:I.refs.length,ordinary_reference_bytes:I.refs.reduce((n,r)=>n+r.bytes,0),prior_provider_count:133,retained_provider_count:138,new_provider_count:5,modules,selected_bytes:total,opaque_body_reads_by_reviewer:0,original_parser_invocations:0,old_proof_replays:0,original196_status:"UNDECIDED"};
};
