"use strict";
function verifyReceipt(I,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),J=JSON.parse;
 const canon=v=>JSON.stringify(v,(k,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(n=>[n,x[n]])):x),eq=(a,b)=>canon(a)===canon(b);
 const pin=(s,p)=>eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),pair=p=>({bytes:p.bytes,sha256:p.sha256});
 const C=J(I.case),D=J(I.descriptor.text),B=J(I.batch.text),U=J(I.union),F=I.members,M=I.metadata;
 const V=J(F["evidence/VALIDATION.json"].text),CU=J(F["evidence/CUSTODY_AT_VERIFICATION.json"].text),CTX=J(F.dependency_context.text),AB=J(F.artifact_bindings.text),ID=J(F.run_identity.text);
 ck("receiver authentic successful run",M.terminal.run.id===52446051642&&M.terminal.run.head_sha==="9a2485f286814476291dd1b114ffe97651881b72"&&M.terminal.run.run_attempt===1&&M.terminal.run.status==="completed"&&M.terminal.run.conclusion==="success");
 ck("receiver authentic successful job",M.terminal.job.id===162240421484&&M.terminal.job.run_id===52446051642&&M.terminal.job.status==="completed"&&M.terminal.job.conclusion==="success"&&M.terminal.job.steps.every(s=>s.conclusion==="success"));
 ck("complete saved original",pin(I.original,M.original_pin)&&M.original_origin.commit==="0e32d8d9deb69bb8ec1dfe062abe899f0a456657"&&M.original_requests===1);
 const lines=I.original.split("\n").map(s=>s.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,"")),markers={};
 for(const n of ["GROUP_DATA","GROUP_RESULT","RESULT"]){const p="R95_RECEIVE_LOW_HIGH_RETURN_THREE_"+n+" ",rows=lines.filter(s=>s.startsWith(p));ck("one original marker "+n,rows.length===1);if(rows.length===1)markers[n]=J(rows[0].slice(p.length));}
 ck("no receiver failure marker",!lines.some(s=>s.startsWith("R95_RECEIVE_LOW_HIGH_RETURN_THREE_FAILED ")));
 ck("data-only final original result",markers.RESULT?.status==="CLOSED_VERIFIED_PUBLISHED"&&markers.RESULT.original_requests===1&&markers.RESULT.native_processes===0&&markers.RESULT.ref_mutations===0);
 ck("exact published chain",M.core.sha==="4b32cd08261fb68aff394f872f8c1daa6e49a78d"&&M.core.parents.length===1&&M.core.parents[0].sha===M.terminal.run.head_sha&&M.descriptor.parents.length===1&&M.descriptor.parents[0].sha===M.core.sha&&M.final.parents.length===1&&M.final.parents[0].sha===M.descriptor.sha);
 ck("original data marker actual tree",markers.GROUP_DATA?.commit===M.core.sha&&markers.GROUP_DATA.tree===M.core.tree.sha);
 ck("original descriptor complete pin",pin(I.descriptor.text,I.descriptor.origin)&&I.descriptor.actual_sha===I.descriptor.origin.git_blob&&eq(markers.GROUP_RESULT?.descriptor_origin,I.descriptor.origin));
 ck("original batch complete pin",pin(I.batch.text,I.batch.origin)&&I.batch.actual_sha===I.batch.origin.git_blob&&eq(markers.RESULT?.batch_origin,I.batch.origin)&&markers.RESULT.final_commit===M.final.sha&&markers.RESULT.tree===M.final.tree.sha);
 ck("descriptor scope3/5/9/24/141",D.status==="VERIFIED"&&D.schema==="p196-verified-original-modules-receiving-v2"&&D.selected_member_count===24&&D.original_stage_receipts===9&&D.historical_context_provider_count===141&&Object.keys(D.providers).length===3&&C.providers.reduce((n,p)=>n+p.endpoints.length,0)===5);
 ck("batch exact scope",B.status==="VERIFIED"&&B.schema==="p196-verified-one-original-low-high-return-three-bundle-batch-v1"&&B.group_count===1&&B.selected_module_count===3&&B.full_endpoint_count===5&&B.original_stage_receipts===9&&B.selected_member_count===24&&B.received_original_requests===1);
 ck("exact module order",eq(D.module_order,C.providers.map(p=>p.module))&&eq(B.module_order,D.module_order)&&eq(markers.GROUP_RESULT.module_order,D.module_order));
 ck("original failure partition retained",C.original_conclusion==="failure"&&C.full_cohort_acceptance_present===false&&eq(D.original_partition,C.original_partition)&&eq(V.original_partition,C.original_partition));
 ck("original native identity retained",eq(D.original,C.original)&&D.receiver.run_id===52446051642&&D.receiver.run_attempt===1&&D.receiver.head===M.terminal.run.head_sha&&D.receiver.reviewed_source_commit==="75e37b6784e695cd69ce05f8ddab8aca065ae58a");
 ck("zero accepted-proof rebuilds",D.native_processes===0&&D.accepted_proof_processes===0&&D.ref_mutations===0&&B.native_processes===0&&B.accepted_proof_processes===0&&B.ref_mutations===0);
 ck("actual one archive verified",CU.original_download_requests===1&&CU.original_bytes_verified===true&&CU.selected_members_verified===true&&CU.selected_member_count===24&&eq(CU.original,C.original)&&CU.actual_zip.bytes===C.original.zip_bytes&&CU.actual_zip.sha256===C.original.zip_sha256&&CU.actual_tar_gzip.bytes===C.original.tar_bytes&&CU.actual_tar_gzip.sha256===C.original.tar_sha256);
 ck("validation result3/24/9",V.status==="VERIFIED"&&V.selected_member_count===24&&V.original_stage_receipts===9&&V.historical_context_provider_count===141&&eq(V.module_order,D.module_order)&&eq(V.providers,D.providers));
 const prefix=I.output_prefix+"/",leafMap=Object.fromEntries(M.actual_tree.tree.filter(x=>x.type==="blob").map(x=>[prefix+x.path,x]));
 ck("actual output subtree32 leaves",!M.actual_tree.truncated&&Object.keys(leafMap).length===32);
 const expectedNames=C.providers.flatMap(p=>Object.values(p.member_paths)).concat(Object.values(C.shared_member_paths));
 ck("exact selected members24",Object.keys(D.carrier.members).length===24&&Object.keys(V.selected_members).length===24&&eq(Object.values(D.carrier.members).map(x=>x.original_member).sort(),expectedNames.sort()));
 for(const [id,m]of Object.entries(D.carrier.members)){
  const leaf=leafMap[m.path];ck("actual selected Git leaf "+id,leaf&&leaf.sha===m.git_blob&&leaf.size===m.bytes&&m.commit===M.core.sha&&eq(pair(m),pair(V.selected_members[m.original_member]))&&m.git_blob===V.selected_members[m.original_member].git_blob);
  if(!id.endsWith("/object"))ck("whole received ordinary member "+id,F[id]&&pin(F[id].text,m)&&F[id].actual_sha===m.git_blob);
 }
 for(const[id,f]of Object.entries(F).filter(([k])=>k.startsWith("evidence/"))){const leaf=leafMap[f.origin.path];ck("whole verification evidence "+id,pin(f.text,f.pin)&&f.actual_sha===f.pin.git_blob&&leaf&&leaf.sha===f.pin.git_blob&&leaf.size===f.pin.bytes);}
 const tar=J(F["evidence/TAR_INVENTORY.json"].text),zip=J(F["evidence/ZIP_INVENTORY.json"].text);
 ck("single original inner member",zip.length===1&&zip[0].path===C.original.tar_member&&zip[0].bytes===C.original.tar_bytes);
 ck("bounded regular tar inventory",tar.length<=C.limits.max_tar_members&&tar.every(x=>x.type==="regular")&&tar.reduce((n,x)=>n+x.bytes,0)<=C.limits.max_total_uncompressed_bytes);
 for(const m of Object.values(D.carrier.members))ck("unique selected tar entry "+m.original_member,tar.filter(x=>x.path===m.original_member&&x.bytes===m.bytes).length===1);
 ck("full context and actual identity",CTX.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&CTX.head===C.original.head&&CTX.old_module_count===141&&CTX.provider_union_count===141&&H(F.dependency_context.text).sha256===C.dependency_context_sha256&&D.dependency_context_sha256===C.dependency_context_sha256&&ID.source_commit===C.original.head&&ID.github_run_id===String(C.original.run_id)&&ID.github_run_attempt==="1"&&ID.full_cohort_acceptance_present===false);
 ck("context no historical proof process",CTX.old_builds===0&&CTX.old_replays===0&&CTX.new_tool_builds===0&&CTX.ledger_written===false);
 ck("all141 providers retained",U.providers.length===141&&Object.keys(CTX.dependencies).length===141&&eq(D.expected_old_objects,C.expected_old_objects));
 const available={};for(const p of U.providers){available[p.module]={source:pair(p.source),object:pair(p.object)};const dep=CTX.dependencies[p.module];ck("retained full provider "+p.module,dep&&eq(dep.source,available[p.module].source)&&eq(dep.object,available[p.module].object)&&eq(C.expected_old_objects[p.module],available[p.module].object));}
 for(const p of C.providers){
  const q=D.providers[p.module],source=F[p.module+"/source"].text,audit=F[p.module+"/audit"].text,record=J(F[p.module+"/accepted_record"].text);
  ck("source/object acceptance "+p.module,q&&eq(q.source,pair(p.source))&&eq(q.object,p.object)&&eq(q.imports,p.imports)&&q.accepted_key===null&&eq(record,p.accepted_record)&&D.accepted_records.some(x=>eq(x,record)));
  ck("literal source/audit "+p.module,source===I.source_files[p.module].source&&audit===I.source_files[p.module].audit&&pin(source,p.source)&&pin(audit,p.audit));
  ck("complete public interface "+p.module,eq(D.full_public_types[p.module],p.full_type)&&eq(record.endpoints,p.endpoints));
  for(const dep of p.imports)ck("exact direct source/object pair "+p.module+" -> "+dep,eq(p.direct_dependency_pins[dep],available[dep]));
  for(const role of ["compile","replay","audit"]){const text=F[p.module+"/"+role+"_receipt"].text,row=J(text),old=p.saved_stage_records.find(x=>x.kind===row.kind),receipt=record.stage_receipts.find(x=>x.name.endsWith("-"+role));
   ck("original PASS receipt "+p.module+"/"+role,row.status==="PASS"&&row.returncode===0&&eq(row,old)&&receipt?.status==="PASS"&&H(text).sha256===receipt.sha256);
   ck("stage direct objects "+p.module+"/"+role,eq(row.direct_dependency_bindings,Object.fromEntries(p.imports.map(n=>[n,available[n].object]))));
  }
  for(const ep of p.endpoints)ck("accepted standard endpoint axioms "+ep,record.observed_axioms[ep].every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));
  const srcMember=D.carrier.members[p.module+"/source"],objMember=D.carrier.members[p.module+"/object"];
  ck("original artifact source/object bindings "+p.module,eq(AB.files[srcMember.original_member],pair(srcMember))&&eq(AB.files[objMember.original_member],pair(objMember)));
  available[p.module]={source:pair(p.source),object:p.object};
 }
 ck("prospective144 exact uniqueness",Object.keys(available).length===144);
 ck("saved CASE actual leaf",D.case_origin.git_blob===H(I.case).git_blob&&D.case_origin.bytes===H(I.case).bytes&&leafMap[D.case_origin.path]?.sha===D.case_origin.git_blob);
 return{schema:"root95-three-low-high-custody-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Actual successful receiving execution plus complete ordinary Git readbacks and selected binary Git leaf identities. Binary bodies were hash-verified by the reviewed receiver against the original archive; this observer did not download or replay them."};
}
module.exports={verifyReceipt};