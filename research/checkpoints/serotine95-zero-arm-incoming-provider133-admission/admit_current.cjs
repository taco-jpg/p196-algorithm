"use strict";
module.exports=function(I,H){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const f=Object.fromEntries(I.refs.map(r=>[r.id,r])),J=k=>JSON.parse(f[k].content);
const D=J("descriptor"),B=J("batch"),C=J("file:cases/run-52385031878/CASE.json"),V=C.providers[0],m=V.module;
const val=J("receivedMeta:VALIDATION.json"),cust=J("receivedMeta:CUSTODY_AT_VERIFICATION.json"),dc=J("received:dependency_context"),ident=J("received:run_identity"),meta=J("originalReturned:ORIGINAL_METADATA.json"),intake=J("originalReturned:INTAKE_RECEIPT.json"),oldMeta=J("receivedMeta:ORIGINAL_METADATA.json");
const leaves=Object.fromEntries(I.output_delta.map(x=>[x.path,x.after]));
for(const r of I.refs)ck("whole input "+r.id,eq(H(r.content),pin(r))&&r.returned_git_blob===r.git_blob);
ck("18 additive output paths",I.output_delta.length===18&&I.output_delta.every(x=>x.before===null&&x.path.startsWith("research/checkpoints/serotine95-received-zero-arm-incoming-original/")));
for(const r of I.refs.filter(x=>x.id.startsWith("received")||["descriptor","batch"].includes(x.id))){const l=leaves[r.path];ck("actual ordinary Git leaf "+r.id,l?.type==="blob"&&l.mode==="100644"&&l.sha===r.git_blob&&l.size===r.bytes);}
for(const [key,parent]of [["core",D.receiver.head],["descriptor",I.commits.core.sha],["batch",I.commits.descriptor.sha],["retirement",D.receiver.head]])ck("actual ancestry "+key,eq(I.commits[key].parents.map(x=>x.sha),[parent]));
ck("actual core/tree",I.commits.core.sha===D.carrier.commit&&I.commits.core.tree.sha===D.carrier.tree);
ck("whole literal case",f["receivedMeta:CASE.json"].content===f["file:cases/run-52385031878/CASE.json"].content);
ck("single exact verified module",D.status==="VERIFIED"&&B.status==="VERIFIED"&&eq(D.module_order,[m])&&eq(B.module_order,[m])&&m==="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions"&&Object.keys(D.providers).length===1);
ck("five endpoints ten members three receipts",B.full_endpoint_count===5&&B.selected_module_count===1&&B.selected_member_count===10&&D.selected_member_count===10&&D.original_stage_receipts===3&&B.original_stage_receipts===3&&Object.keys(D.carrier.members).length===10);
ck("all complete APIs",eq(D.full_public_types[m],V.full_type)&&V.endpoints.length===5);
ck("complete accepted record",eq(J("received:"+m+"/accepted_record"),V.accepted_record)&&eq(D.accepted_records,[V.accepted_record]));
ck("five standard axiom records",V.endpoints.every(e=>V.accepted_record.observed_axioms[e].every(a=>["Classical.choice","Quot.sound","propext"].includes(a))));
ck("source/object/import bindings",eq(D.providers[m].source,{bytes:V.source.bytes,sha256:V.source.sha256})&&eq(D.providers[m].object,V.object)&&eq(D.providers[m].imports,V.imports));
ck("whole source and audit",eq(H(f["received:"+m+"/source"].content),V.source)&&eq(H(f["received:"+m+"/audit"].content),V.audit));
let total=0;
for(const [role,o]of Object.entries(D.carrier.members)){const l=leaves[o.path];total+=o.bytes;ck("actual carrier "+role,o.commit===D.carrier.commit&&l?.sha===o.git_blob&&l.size===o.bytes&&eq(pin(o),val.selected_members[o.original_member]));if(role!==m+"/object")ck("whole carrier "+role,eq(H(f["received:"+role].content),pin(o)));}
const obj=D.carrier.members[m+"/object"];
ck("exact native object",obj.bytes===1370544&&obj.sha256==="988ebf0efa866bf4b5ea5918a54901139142c9c0cdb68eba4aa6a044d7a36148"&&obj.git_blob==="d6786e2d724606d29b80e77a796549531caa4359");
ck("1724500 selected bytes within cap",total===1724500&&total<=C.limits.max_selected_total_bytes);
ck("current validation",val.status==="VERIFIED"&&eq(val.providers,D.providers)&&val.original_stage_receipts===3&&val.selected_member_count===10);

for(const [i,role]of ["compile_receipt","replay_receipt","audit_receipt"].entries()){const r=J("received:"+m+"/"+role);ck("complete PASS receipt "+role,eq(r,V.saved_stage_records[i])&&H(f["received:"+m+"/"+role].content).sha256===V.accepted_record.stage_receipts[i].sha256&&r.status==="PASS"&&r.returncode===0&&!r.timed_out&&!r.interrupted&&!r.warning_seen);}
ck("132 retained object identities",Object.keys(dc.dependencies).length===132&&Object.keys(C.expected_old_objects).length===132&&eq(Object.fromEntries(Object.entries(dc.dependencies).map(([k,v])=>[k,v.object])),C.expected_old_objects)&&eq(D.expected_old_objects,C.expected_old_objects));
ck("unchanged historical context",dc.provider_union_count===132&&dc.old_module_count===132&&dc.old_builds===0&&dc.old_replays===0&&dc.new_tool_builds===0&&D.historical_context_provider_count===132);
for(const dep of V.imports)ck("direct dependency "+dep,eq(dc.dependencies[dep].source,V.direct_dependency_pins[dep].source)&&eq(dc.dependencies[dep].object,V.direct_dependency_pins[dep].object));
ck("original dependency context hash",H(f["received:dependency_context"].content).sha256===C.dependency_context_sha256&&D.dependency_context_sha256===C.dependency_context_sha256);
ck("full partial outcome retained",eq(D.original_partition,C.original_partition)&&eq(val.original_partition,C.original_partition)&&eq(D.original,C.original)&&D.original_source_packet_commit===C.original_source_packet_commit);
ck("original native identity",ident.source_commit===C.original.head&&ident.github_run_id==="52385031878"&&ident.github_run_attempt==="1"&&ident.github_job==="standalone"&&ident.full_cohort_acceptance_present===false&&!ident.canonical_verifier_invoked&&!ident.canonical_ledger_written);
ck("original run/job metadata",oldMeta.run.id===52385031878&&oldMeta.run.head_sha===C.original.head&&oldMeta.run.run_attempt===1&&oldMeta.run.conclusion==="failure"&&oldMeta.job.id===162034972129&&oldMeta.job.conclusion==="failure");
ck("actual ZIP and inner bundle",oldMeta.artifact.id===18086283657&&oldMeta.artifact.size_in_bytes===C.original.zip_bytes&&oldMeta.artifact.digest==="sha256:"+C.original.zip_sha256&&cust.actual_zip.bytes===C.original.zip_bytes&&cust.actual_zip.sha256===C.original.zip_sha256&&cust.actual_tar_gzip.bytes===C.original.tar_bytes&&cust.actual_tar_gzip.sha256===C.original.tar_sha256);
ck("one verified archive transfer",cust.original_download_requests===1&&cust.original_bytes_verified&&cust.selected_members_verified&&cust.status==="VERIFIED_UNPUBLISHED"&&D.received_original_requests===1&&B.received_original_requests===1);
ck("current receiver exact identity",D.receiver.head==="480949342ea5e5ac51e0018094e0cea55f1aad90"&&D.receiver.run_id===52390386612&&D.receiver.run_attempt===1&&D.receiver.job==="receive"&&D.receiver.reviewed_source_commit==="bbecb1693cffc64d356692237a34c3fed228c3ff");
ck("actual current completed success",meta.run.id===52390386612&&meta.run.head_sha===D.receiver.head&&meta.run.event==="push"&&meta.run.run_attempt===1&&meta.run.status==="completed"&&meta.run.conclusion==="success"&&meta.job.id===162053138471&&meta.job.status==="completed"&&meta.job.conclusion==="success");
ck("current original spent once",I.original_log_latch==="CLOSED_SPENT1"&&intake.original_endpoint_requests===1&&intake.original_log_latch==="CLOSED_SPENT1"&&intake.receiver_result.original_requests===1&&intake.receiver_result.status==="CLOSED_VERIFIED_PUBLISHED");
ck("workflow actually retired",I.retired&&I.retirement_delta.length===4&&I.retirement_delta.filter(x=>x.after===null).length===1&&I.retirement_delta.some(x=>x.path===".github/workflows/research-serotine95-receive-zero-arm-incoming.yml"&&x.after===null));
ck("old original/parser remain closed",I.old_native_original_closed&&I.old_native_parser_closed&&intake.old_native_original_and_parser==="CLOSED_SPENT1_UNCHANGED");
ck("no compiler replay or ref operation",D.native_processes===0&&D.accepted_proof_processes===0&&D.ref_mutations===0&&B.native_processes===0&&B.accepted_proof_processes===0&&B.ref_mutations===0);
ck("standalone acceptance has no canonical key",D.providers[m].acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&D.providers[m].accepted_key===null&&D.canonical_keys[m]===null);
ck("one new provider132to133",I.prior_count===132&&!Object.hasOwn(C.expected_old_objects,m)&&Object.keys({...C.expected_old_objects,[m]:V.object}).length===133);
return{schema:"p196-root95-incoming-object-admission-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,ordinary_reference_count:I.refs.length,ordinary_reference_bytes:I.refs.reduce((n,r)=>n+r.bytes,0),retained_provider_count:133,new_provider_count:1,admitted_module:m,object:V.object,selected_bytes:total,opaque_body_reads_by_reviewer:0,original_parser_invocations:0,old_proof_replays:0,original196_status:"UNDECIDED"};
};
