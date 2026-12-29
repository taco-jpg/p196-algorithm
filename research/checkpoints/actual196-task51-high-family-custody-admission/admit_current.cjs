"use strict";
function admit(I,Z,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),canon=v=>JSON.stringify(v,(k,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(n=>[n,x[n]])):x),eq=(a,b)=>canon(a)===canon(b),J=JSON.parse,pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const d=J(Z.descriptor),b=J(Z.batch),v=J(Z.validation),c=J(Z.custody),C=J(I.files["cases/run-52428315379/CASE.json"]),R=J(I.refs.result.text),U=J(I.refs["runtime/PROVIDER_UNION139.json"].text);
 ck("exact ancestry",eq(Z.parents.core,["9f91993301122a3e2bf54787e9a4f4ffb0dbd945"])&&eq(Z.parents.descriptor,["64c963cca613d1a41f8813edb8ea3cfec47b72c1"])&&eq(Z.parents.batch,["9d04abc25fd3be8fc77ab94e50f53485e1d3487c"]));
 ck("exact receiver",d.receiver.head==="9f91993301122a3e2bf54787e9a4f4ffb0dbd945"&&d.receiver.run_id===52434859796&&d.receiver.run_attempt===1&&d.receiver.job==="receive"&&d.receiver.reviewed_source_commit==="74d78da0ea4ef1f75e10a612f5e28f09805f3634");
 ck("verified2/4/6/17",d.status==="VERIFIED"&&b.status==="VERIFIED"&&v.status==="VERIFIED"&&d.selected_member_count===17&&d.original_stage_receipts===6&&b.selected_module_count===2&&b.full_endpoint_count===4&&b.group_count===1);
 ck("one transfer consumed",d.received_original_requests===1&&b.received_original_requests===1&&c.original_download_requests===1&&c.original_bytes_verified&&c.selected_members_verified);
 ck("no native or ref work",d.native_processes===0&&d.accepted_proof_processes===0&&d.ref_mutations===0&&b.native_processes===0&&b.ref_mutations===0);
 ck("original identity partition literal",eq(d.original,C.original)&&eq(c.original,C.original)&&eq(d.original_partition,R.partition)&&eq(v.original_partition,R.partition));
 ck("actual original ZIP and bundle",c.actual_zip.bytes===C.original.zip_bytes&&c.actual_zip.sha256===C.original.zip_sha256&&c.actual_tar_gzip.bytes===C.original.tar_bytes&&c.actual_tar_gzip.sha256===C.original.tar_sha256);
 ck("CASE exact source and actual leaf",H(I.files["cases/run-52428315379/CASE.json"]).git_blob===d.case_origin.git_blob&&Z.case_leaf.sha===d.case_origin.git_blob&&Z.case_leaf.size===d.case_origin.bytes);
 ck("17 actual members",Object.keys(d.carrier.members).length===17&&Object.keys(Z.leaves).length===17&&d.carrier.commit==="64c963cca613d1a41f8813edb8ea3cfec47b72c1"&&d.carrier.tree==="794255a96805b5a67775bd9a983379270f9e15a3");
 for(const[key,o]of Object.entries(d.carrier.members)){const leaf=Z.leaves[key].leaf;ck("actual carrier "+key,leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===o.git_blob&&leaf.size===o.bytes&&o.commit===d.carrier.commit);ck("validated carrier "+key,eq(v.selected_members[o.original_member],{bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob}));if(!key.endsWith("/object"))ck("whole ordinary "+key,eq(H(Z.ordinary[key]),{bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob}));}
 const ctx=J(Z.ordinary.dependency_context),ids=J(Z.ordinary.run_identity),art=J(Z.ordinary.artifact_bindings);
 ck("complete context hash",H(Z.ordinary.dependency_context).sha256===d.dependency_context_sha256&&d.dependency_context_sha256===C.dependency_context_sha256);
 ck("139 context retained",d.historical_context_provider_count===139&&ctx.old_module_count===139&&ctx.source_object_files===278&&Object.keys(ctx.dependencies).length===139&&eq(d.expected_old_objects,C.expected_old_objects));
 ck("context import-only",ctx.old_builds===0&&ctx.old_replays===0&&ctx.new_tool_builds===0&&ctx.lake_trace_synthesized===false&&ctx.ledger_written===false);
 for(const p of U.providers)ck("retained full pair "+p.module,eq(pair(ctx.dependencies[p.module].source),pair(p.source))&&eq(pair(ctx.dependencies[p.module].object),pair(p.object)));
 ck("original runtime identity",ids.source_commit===C.original.head&&ids.github_run_id===String(C.original.run_id)&&ids.github_run_attempt==="1"&&ids.github_job==="standalone"&&ids.full_cohort_acceptance_present===false);
 for(const[key,o]of Object.entries(d.carrier.members))if(key!=="artifact_bindings")ck("original artifact pin "+key,eq(art.files[o.original_member],pair(o)));
 ck("module order",eq(d.module_order,C.providers.map(p=>p.module))&&eq(b.module_order,d.module_order)&&eq(v.module_order,d.module_order));
 let count=0;
 for(const p of C.providers){const actual=d.providers[p.module],ar=J(Z.ordinary[p.module+"/accepted_record"]);
 ck("accepted record "+p.module,eq(ar,p.accepted_record)&&eq(ar,d.accepted_records.find(a=>a.module===p.module)));
 ck("accepted provider "+p.module,eq(actual.source,pair(p.source))&&eq(actual.object,p.object)&&eq(actual.imports,p.imports)&&actual.accepted_key===null&&actual.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
 ck("full public interface "+p.module,eq(d.full_public_types[p.module],p.full_type));
 ck("exact source audit "+p.module,eq(H(Z.ordinary[p.module+"/source"]),p.source)&&eq(H(Z.ordinary[p.module+"/audit"]),p.audit));
 ck("opaque object metadata "+p.module,d.carrier.members[p.module+"/object"].sha256===p.object.sha256&&d.carrier.members[p.module+"/object"].bytes===p.object.bytes);
 for(const kind of ["compile","replay","audit"]){const raw=Z.ordinary[p.module+"/"+kind+"_receipt"],st=J(raw),expected=p.saved_stage_records.find(x=>x.kind===kind),receipt=ar.stage_receipts.find(x=>x.name===String(p.original_target_index).padStart(2,"0")+"-"+kind);ck("whole original PASS "+p.module+"/"+kind,eq(st,expected)&&st.status==="PASS"&&st.returncode===0&&H(raw).sha256===receipt.sha256&&receipt.status==="PASS");}count+=ar.endpoints.length;}
 ck("four endpoints",count===4);ck("descriptor and batch bind",b.groups.length===1&&b.groups[0].descriptor_origin.git_blob===H(Z.descriptor).git_blob&&b.groups[0].data_core_commit===d.carrier.commit);
 ck("no canonical keys or conjecture claim",Object.values(d.canonical_keys).every(x=>x===null)&&d.original196_status==="UNDECIDED");
 return{schema:"root95-task51-high-family-custody-admission-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Current custody checks of15 whole ordinary members and17 actual Git leaves. Two opaque objects are bound by the reviewed executed receiver and actual leaf metadata. No object reacquisition, archive retry, native proof replay or transcript-parser invocation."};
}module.exports={admit};
