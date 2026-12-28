function checkWidthElevenReceivedData(I,H){
 const C=JSON.parse(I.case),D=JSON.parse(I.descriptor),B=JSON.parse(I.batch),U=JSON.parse(I.base_union),V=C.providers[0],M=V.module,F=I.ordinary_members;
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},pair=x=>({bytes:x.bytes,sha256:x.sha256});
 ck("actual verified one-provider batch",B.status==="VERIFIED"&&B.selected_module_count===1&&B.full_endpoint_count===2&&B.selected_member_count===10&&B.received_original_requests===1);
 ck("exact verified descriptor",D.status==="VERIFIED"&&D.schema==="p196-verified-original-modules-receiving-v2"&&eq(D.module_order,[M])&&D.selected_member_count===10&&D.original_stage_receipts===3);
 ck("exact receiving process boundary",D.native_processes===0&&D.accepted_proof_processes===0&&D.ref_mutations===0&&D.received_original_requests===1);
 ck("literal original group",eq(D.original,C.original)&&eq(D.original_partition,C.original_partition)&&D.purpose===C.purpose&&D.original_source_packet_commit===C.original_source_packet_commit);
 ck("whole CASE identity",eq(H(I.case),{bytes:D.case_origin.bytes,sha256:D.case_origin.sha256,git_blob:D.case_origin.git_blob}));
 ck("all complete historical117 metadata",D.historical_context_provider_count===117&&eq(D.expected_old_objects,C.expected_old_objects)&&D.dependency_context_sha256===C.dependency_context_sha256);
 ck("complete accepted record and type custody",eq(D.accepted_records,[V.accepted_record])&&eq(D.full_public_types,{[M]:V.full_type})&&eq(D.canonical_keys,{[M]:null}));
 ck("actual carrier identity",D.carrier.commit==="e84481b8f7efeae92ba0676244d1a8197c509fff"&&D.carrier.tree==="ccb2d428cd4ef78262823df6ff0d7256b2498fee"&&D.carrier.format==="immutable-git-members"&&D.case_origin.commit===D.carrier.commit);
 ck("actual descriptor identity",B.groups[0].descriptor_origin.commit==="a83b478cc913d52c5707b843df091b657a5291ac"&&eq(H(I.descriptor),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,B.groups[0].descriptor_origin[k]]))));
 ck("original native identity distinct from receiver identity",D.original.run_id===52189351223&&D.receiver.run_id===52195687753&&D.receiver.reviewed_source_commit==="8f2b7d70f69f121103d8f86e9b48d3fa7d4d803b");
 const context=JSON.parse(F.dependency_context),identity=JSON.parse(F.run_identity),art=JSON.parse(F.artifact_bindings),accepted=JSON.parse(F[M+"/accepted_record"]);
 ck("whole received accepted record",eq(accepted,V.accepted_record));
 ck("whole received original run identity",identity.source_commit===C.original.head&&identity.github_run_id===String(C.original.run_id)&&identity.github_run_attempt==="1"&&identity.full_cohort_acceptance_present===false&&identity.canonical_ledger_written===false&&identity.canonical_verifier_invoked===false);
 ck("received original117 context exact count",context.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&context.old_module_count===117&&context.provider_union_count===117&&context.source_object_files===234&&Object.keys(context.dependencies).length===117&&context.provider_union_sha256===H(I.base_union).sha256);
 for(const row of U.providers){const dep=context.dependencies[row.module];ck("unchanged original117 source/object "+row.module,dep&&eq(pair(dep.source),pair(row.source))&&eq(pair(dep.object),pair(row.object)));}
 ck("original context process boundary",context.old_builds===0&&context.old_replays===0&&context.new_tool_builds===0&&context.receiver_original_requests===0&&context.ledger_written===false&&context.lake_trace_synthesized===false);
 ck("W11 direct dependencies present before append",V.imports.every(m=>U.order.includes(m)));
 for(const dep of V.imports)ck("literal W11 direct dependency "+dep,["source","object"].every(role=>eq(pair(context.dependencies[dep][role]),V.direct_dependency_pins[dep][role])));
 ck("W11 absent from existing base117",!U.order.includes(M)&&U.providers.length===117);
 ck("source and audit exact complete pins",eq(H(F[M+"/source"]),V.source)&&eq(H(F[M+"/audit"]),V.audit));
 const expectedKeys=[...Object.keys(C.shared_member_paths),...Object.keys(V.member_paths).map(role=>M+"/"+role)].sort();
 ck("exact ten carrier member roles",eq(Object.keys(D.carrier.members).sort(),expectedKeys));
 ck("exact nine ordinary received inputs",eq(Object.keys(F).sort(),expectedKeys.filter(k=>!k.endsWith("/object"))));
 for(const [role,o] of Object.entries(D.carrier.members)){
  ck("whole received role path "+role,o.commit===D.carrier.commit&&o.path===C.output_prefix+"/members/"+o.original_member&&o.original_member===(role.startsWith(M+"/")?V.member_paths[role.slice(M.length+1)]:C.shared_member_paths[role]));
  if(role.endsWith("/object"))ck("W11 accepted object metadata only",eq(pair(o),V.object)&&o.git_blob==="489ec502bad5a8adc564abe9b63b906fc64d7223");
  else ck("complete ordinary member pin "+role,eq(H(F[role]),{bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob}));
  if(role!=="artifact_bindings")ck("original artifact binding "+role,eq(pair(art.files[o.original_member]),pair(o)));
 }
 for(const role of ["compile","replay","audit"]){const raw=F[M+"/"+role+"_receipt"],saved=V.saved_stage_records.find(s=>s.kind===role);ck("complete saved original "+role+" receipt",eq(JSON.parse(raw),saved)&&JSON.parse(raw).status==="PASS"&&H(raw).sha256===V.accepted_record.stage_receipts.find(s=>s.name==="01-"+role).sha256);}
 const selected=Object.values(D.carrier.members).reduce((n,o)=>n+o.bytes,0);
 ck("unchanged restoration transport caps",selected+H(I.descriptor).bytes<=16777216&&V.object.bytes<=8388608&&Object.entries(D.carrier.members).filter(([k])=>!k.endsWith("/object")).every(([,o])=>o.bytes<=1048576));
 return {schema:"p196-width-eleven-provider118-received-metadata-checks-v1",passed:checks.length,failed:0,checks,ordinary_member_bodies:9,opaque_member_body_reads:0,selected_member_bytes:selected,descriptor_bytes:H(I.descriptor).bytes,selected_and_descriptor_bytes:selected+H(I.descriptor).bytes,native_processes:0,original_requests:0,qualification:"Complete received ordinary metadata and exact saved source-stage records only; the object body is not requested and no original parser or accepted Lean process is invoked."};
}
export {checkWidthElevenReceivedData};
