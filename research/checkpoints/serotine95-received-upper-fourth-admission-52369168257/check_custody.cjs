function checkAdmission(X,H){
const checks=[],q=(name,ok)=>checks.push({name,pass:!!ok}),sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),pair=x=>({bytes:x.bytes,sha256:x.sha256}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),serial=x=>JSON.stringify(sort(x),null,2)+"\n";
const C=X.current_case,D=X.descriptor,B=X.batch,V=X.validation,K=X.custody,M=X.original_metadata,CTX=X.dependency_context,ART=X.artifact_bindings,ID=X.run_identity,R=X.native_result,mods=C.providers.map(p=>p.module),leaves=Object.fromEntries(X.deltas.flat().map(x=>[x.path,x.after]));
q("current receiver completed success",X.receiver_run.id===52369168257&&X.receiver_run.head_sha==="2f990aef0fe52133ef8905fa3d3c7b20e3637edc"&&X.receiver_run.run_attempt===1&&X.receiver_run.event==="push"&&X.receiver_run.status==="completed"&&X.receiver_run.conclusion==="success"&&X.receiver_job.id===161980591996&&X.receiver_job.run_id===52369168257&&X.receiver_job.conclusion==="success");
q("exact terminal publication markers",eq(X.marker_counts,{GROUP_DATA:1,GROUP_RESULT:1,RESULT:1,FAILED:0})&&X.terminal.status==="CLOSED_VERIFIED_PUBLISHED"&&X.terminal.original_requests===1&&X.terminal.native_processes===0&&X.terminal.ref_mutations===0);
q("literal current CASE",eq(C,X.saved_case));
for(const[m,parent]of[[X.data_meta,X.receiver_run.head_sha],[X.descriptor_meta,X.data_meta.sha],[X.batch_meta,X.descriptor_meta.sha]])q("actual sole publication parent "+m.sha,eq(m.parents.map(p=>p.sha),[parent]));
q("actual terminal batch tree",X.batch_meta.sha===X.terminal.final_commit&&X.batch_meta.tree.sha===X.terminal.tree);
q("additive publication30+1+1",eq(X.deltas.map(d=>d.length),[30,1,1])&&X.deltas.flat().every(x=>!x.before&&x.after.type==="blob"&&x.after.mode==="100644"&&x.path.startsWith(X.output_prefix+"/")));
q("verified current receiver descriptor",D.schema==="p196-verified-original-modules-receiving-v2"&&D.status==="VERIFIED"&&D.receiver.head===X.receiver_run.head_sha&&D.receiver.reviewed_source_commit==="57f01e924b387b5a8b1930719652beffbb5bddb7"&&D.receiver.run_id===52369168257&&D.receiver.run_attempt===1&&D.receiver.job==="receive");
q("verified current batch",B.schema==="p196-verified-one-original-upper-fourth-bundle-batch-v1"&&B.status==="VERIFIED"&&B.group_count===1&&B.selected_module_count===3&&B.full_endpoint_count===9&&B.selected_member_count===24&&B.original_stage_receipts===9);
q("same three module order",eq(D.module_order,mods)&&eq(B.module_order,mods)&&eq(V.module_order,mods)&&eq(K.module_order,mods)&&eq(Object.keys(D.providers),mods));
q("one exact published group",B.groups.length===1&&eq(B.groups,X.terminal.groups)&&B.groups[0].data_core_commit===X.data_meta.sha&&B.groups[0].descriptor_origin.commit===X.descriptor_meta.sha);
q("exact accepted native records and partition",eq(D.accepted_records,R.accepted)&&eq(D.original_partition,R.partition)&&D.original_source_packet_commit==="680ec6f12f32fdbf8a7ec686bd2576424bb1bc8f"&&eq(D.original,C.original));
q("all nine full endpoint maps",eq(D.full_public_types,Object.fromEntries(C.providers.map(p=>[p.module,p.full_type])))&&Object.values(D.full_public_types).reduce((n,x)=>n+x.endpoints.length,0)===9);
q("same exact frozen dependency context",D.dependency_context_sha256===C.dependency_context_sha256&&H(X.texts.dependency_context).sha256===C.dependency_context_sha256&&CTX.scope_sha256===C.original_scope_pin.sha256);
q("complete129 provider sources and objects",CTX.old_module_count===129&&CTX.source_object_files===258&&D.historical_context_provider_count===129&&V.historical_context_provider_count===129&&Object.keys(CTX.dependencies).length===129&&eq(D.expected_old_objects,C.expected_old_objects)&&X.provider_union.providers.every(p=>eq(pair(CTX.dependencies[p.module].source),pair(p.source))&&eq(pair(CTX.dependencies[p.module].object),pair(p.object))&&eq(pair(p.object),C.expected_old_objects[p.module])));
q("no old proof replay or synthetic ledger",CTX.old_builds===0&&CTX.old_replays===0&&CTX.new_tool_builds===0&&CTX.lake_trace_synthesized===false&&CTX.ledger_written===false);
q("official runtime pins",CTX.toolchain.checker.sha256===C.runtime.checker_sha256&&CTX.toolchain.lean.sha256===C.runtime.lean_sha256);
q("exact original metadata",M.artifact.id===18077828936&&M.artifact.size_in_bytes===C.original.zip_bytes&&M.artifact.digest==="sha256:"+C.original.zip_sha256&&M.artifact.expired===false&&M.run.id===52362779322&&M.run.head_sha===C.original.head&&M.run.run_attempt===1&&M.run.conclusion==="success"&&M.job.id===161958734246&&M.job.conclusion==="success");
q("actual exact ZIP and inner bytes",K.actual_zip.bytes===C.original.zip_bytes&&K.actual_zip.sha256===C.original.zip_sha256&&K.actual_tar_gzip.bytes===C.original.tar_bytes&&K.actual_tar_gzip.sha256===C.original.tar_sha256);
q("one transfer and verified members",K.original_download_requests===1&&K.original_bytes_verified===true&&K.selected_members_verified===true&&K.selected_member_count===24&&D.received_original_requests===1&&B.received_original_requests===1);
q("no native execution canonical key or ref mutation",D.native_processes===0&&D.accepted_proof_processes===0&&D.ref_mutations===0&&B.native_processes===0&&B.accepted_proof_processes===0&&B.ref_mutations===0&&Object.values(D.canonical_keys).every(x=>x===null)&&D.original196_status==="UNDECIDED");
q("actual original identity",ID.source_commit===C.original.head&&ID.github_run_id==="52362779322"&&ID.github_run_attempt==="1"&&ID.github_job==="standalone"&&ID.full_cohort_acceptance_present===true&&ID.canonical_verifier_invoked===false&&ID.canonical_ledger_written===false);
q("carrier exact24 data members",D.carrier.format==="immutable-git-members"&&D.carrier.commit===X.data_meta.sha&&D.carrier.tree===X.data_meta.tree.sha&&Object.keys(D.carrier.members).length===24);
q("validation exact24+9",V.status==="VERIFIED"&&V.selected_member_count===24&&V.original_stage_receipts===9&&V.native_processes===0&&V.accepted_proof_processes===0&&Object.keys(V.selected_members).length===24&&eq(V.providers,D.providers));
for(const[key,ref]of Object.entries(D.carrier.members)){
 q("actual complete carrier leaf "+key,ref.commit===X.data_meta.sha&&leaves[ref.path]?.sha===ref.git_blob&&leaves[ref.path]?.size===ref.bytes&&leaves[ref.path]?.mode==="100644");
 q("actual member pin authority "+key,eq(pin(ref),V.selected_members[ref.original_member])&&(key==="artifact_bindings"||eq(pair(ref),ART.files[ref.original_member])));
}
const total=Object.values(V.selected_members).reduce((n,x)=>n+x.bytes,0),tar=Object.fromEntries(X.tar_inventory.map(x=>[x.path,x]));
q("selected byte cap",total===5470591&&total<=C.limits.max_selected_total_bytes);
q("exact ZIP inventory",X.zip_inventory.length===1&&X.zip_inventory[0].path===C.original.tar_member&&X.zip_inventory[0].bytes===C.original.tar_bytes);
q("bounded unique regular tar inventory",X.tar_inventory.length<=C.limits.max_tar_members&&Object.keys(tar).length===X.tar_inventory.length&&X.tar_inventory.every(x=>x.type==="regular"&&Number.isInteger(x.bytes)&&x.bytes>=0)&&X.tar_inventory.reduce((n,x)=>n+x.bytes,0)<=C.limits.max_total_uncompressed_bytes);
for(const p of C.providers){
 q("new accepted provider "+p.module,!Object.hasOwn(C.expected_old_objects,p.module)&&eq(D.providers[p.module],{source:pair(p.source),object:p.object,imports:p.imports,accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"}));
 for(const role of ["source","audit","object"]){const ref=D.carrier.members[p.module+"/"+role];q("exact original "+role+" "+p.module,eq(pair(ref),pair(p[role]))&&tar[ref.original_member]?.bytes===ref.bytes&&(role==="object"||ref.git_blob===p[role].git_blob));}
 q("exact accepted record blob "+p.module,eq(pin(D.carrier.members[p.module+"/accepted_record"]),H(serial(p.accepted_record))));
 for(const[kind,index]of[["compile",0],["replay",1],["audit",2]]){const ref=D.carrier.members[p.module+"/"+kind+"_receipt"];q("exact stage blob "+p.module+" "+kind,eq(pin(ref),H(serial(p.saved_stage_records[index])))&&ref.sha256===p.accepted_record.stage_receipts[index].sha256);}
}
for(const ref of X.references)q("whole ordinary custody input "+ref.id,eq(H(X.texts[ref.id]),pin(ref)));
q("available132 distinct objects",new Set([...Object.keys(C.expected_old_objects),...mods]).size===132);
return checks;
}
module.exports={checkAdmission};