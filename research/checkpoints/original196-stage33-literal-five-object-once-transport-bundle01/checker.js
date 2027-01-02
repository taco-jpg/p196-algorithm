function checkAcceptedFiveTransport(plan,generated,bases,receipts,adoptions,H){
 const records=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ck=(role,name,pass)=>records.push({role,name,pass:!!pass});
 const constant=(s,k)=>{const re=new RegExp("^"+k+" = (.*)$","gm"),ms=[...s.matchAll(re)];if(ms.length!==1)return null;try{return JSON.parse(ms[0][1]);}catch{return null;}};
 for(const row of plan){
  const g=generated.find(x=>x.row.role===row.role),r=JSON.parse(receipts[row.role].text),a=JSON.parse(adoptions[row.role.startsWith("stage_")?"stage_adoption":"literal_adoption"].text),ar=a.source_results.find(x=>x.module===r.module),b=bases[row.mode],bm=JSON.parse(b.manifest),m=JSON.parse(g.manifest),d=JSON.parse(g.delta),act=JSON.parse(g.activation),c=r.compile_carrier,scope=row.role;
  ck(scope,"complete original receipt identity",eq(H(receipts[scope].text),row.receipt));
  ck(scope,"complete Root adoption identity",eq(H(adoptions[scope.startsWith("stage_")?"stage_adoption":"literal_adoption"].text),row.adoption));
  ck(scope,"full original source byte identity",eq(H(r.exact_source_utf8),r.source));
  ck(scope,"one source invocation and full three-gate PASS",r.invocations===1&&r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status&&Object.keys(r.stages).sort().join(",")==="compile,imported_axiom_audit,official_checker"&&Object.values(r.stages).every(x=>x.exit_code===0&&x.wall_timeout===false));
  ck(scope,"no provider proof replay in original receipt",r.accepted_provider_compiles===0&&r.accepted_provider_replays===0);
  ck(scope,"adoption same complete receipt/source/object",!!ar&&eq(ar.receipt,row.receipt)&&eq(ar.source,r.source)&&eq(ar.object,r.object));
  ck(scope,"actual accepted run/head/job, not earlier zero-entry run",String(a.run_id)===c.run&&a.head===c.head&&r.original_entry.binding.run_id===c.run&&r.original_entry.binding.head===c.head&&r.original_entry.binding.job_id===a.job_id);
  ck(scope,"same actual compile object",r.object_versions.length===1&&eq(r.object_versions[0].identity,r.object));
  ck(scope,"immutable complete compile package",r.compile_preserved_before_checker===true&&c.immutable_overwrite===false&&c.transport.exit_code===0&&c.transport.wall_timeout===false&&eq(c.transport.package,c.package)&&c.transport.artifact_name===c.artifact_name);
  const expected={PREFIX:row.prefix,WORKFLOW:row.workflow_path,ORIGINAL_RUN:Number(c.run),ORIGINAL_HEAD:c.head,ARTIFACT_ID:c.artifact_id,ARTIFACT_NAME:c.artifact_name,OUTER:c.outer_archive,PACKAGE:c.package,OBJECT:r.object,SOURCE:r.source,ORIGINAL_RECEIPT:row.receipt,ROOT_ADOPTION:row.adoption,PACKAGE_MEMBER:c.package_member,OBJECT_MEMBER:"object/"+r.module.replaceAll(".","/")+".olean",SOURCE_MEMBER:"source/"+r.module.replaceAll(".","/")+".lean"};
  for(const[k,v]of Object.entries(expected))ck(scope,"actual controller constant "+k,eq(constant(g.controller,k),v));
  ck(scope,"literal original HTTP/resource limits",eq(constant(g.controller,"LIMITS"),bm.limits)&&eq(m.limits,bm.limits));
  const stop=g.controller.indexOf("FRAME_PREFIX = "),oldStop=b.controller.indexOf("FRAME_PREFIX = ");
  ck(scope,"all13 functions and2 classes plus entire trailer literal",stop>=0&&g.controller.slice(stop)===b.controller.slice(oldStop)&&[...g.controller.matchAll(/^def /gm)].length===13&&[...g.controller.matchAll(/^class /gm)].length===2);
  ck(scope,"all imports and repository prefix literal",g.controller.slice(0,g.controller.indexOf("PREFIX = "))===b.controller.slice(0,b.controller.indexOf("PREFIX = ")));
  ck(scope,"single exact reversible constant span",d.spans.length===1&&d.spans.every(s=>b.controller.slice(s.before_start,s.before_end)===s.before&&g.controller.slice(s.after_start,s.after_end)===s.after&&b.controller.slice(0,s.before_start)+s.after+b.controller.slice(s.before_end)===g.controller&&g.controller.slice(0,s.after_start)+s.before+g.controller.slice(s.after_end)===b.controller));
  ck(scope,"delta whole identities",eq(d.basis,H(b.controller))&&eq(d.current,H(g.controller)));
  ck(scope,"manifest exact schema field set",eq(Object.keys(m).sort(),Object.keys(bm).sort()));
  ck(scope,"manifest remains inert with no distinct review invention",m.status==="PREPARED_NO_TRANSPORT_AUTHORITY"&&m.distinct_root_review===null);
  ck(scope,"manifest binds exact controller/workflow",eq(m.controller,H(g.controller))&&eq(m.workflow,H(g.workflow)));
  const fields={prefix:expected.PREFIX,workflow_path:expected.WORKFLOW,original_run:expected.ORIGINAL_RUN,original_head:expected.ORIGINAL_HEAD,artifact_id:expected.ARTIFACT_ID,artifact_name:expected.ARTIFACT_NAME,outer_archive:expected.OUTER,package:expected.PACKAGE,package_member:expected.PACKAGE_MEMBER,object:expected.OBJECT,object_member:expected.OBJECT_MEMBER,source:expected.SOURCE,original_receipt:expected.ORIGINAL_RECEIPT,root_adoption:expected.ROOT_ADOPTION};
  for(const[k,v]of Object.entries(fields))ck(scope,"actual manifest value "+k,eq(m[k],v));
  ck(scope,"exact five allowed archive members",eq(m.allowed_members,[expected.SOURCE_MEMBER,"compile_receipt.json","compile.stdout.txt","compile.stderr.txt",expected.OBJECT_MEMBER].sort()));
  ck(scope,"workflow exact prefix/name-only substitution",g.workflow===b.workflow.replaceAll(bm.prefix.split("/").pop(),row.stem).replaceAll(bm.object_member.split("/").pop().replace(".olean",""),r.module.split(".").pop()));
  ck(scope,"ACTIVATE-only path present once",g.workflow.split(row.prefix+"/ACTIVATE.json").length===2&&g.workflow.includes("timeout-minutes: 6")&&g.workflow.includes("cancel-in-progress: false"));
  ck(scope,"inert activation exact object and one attempt",act.static_parent==="ROOT_FILL_EXACT_STATIC_COMMIT_AFTER_PUBLICATION"&&act.manifest==="ROOT_FILL_EXACT_FROZEN_MANIFEST_IDENTITY"&&act.max_attempts===1&&act.read_original_artifact_once===true&&eq(act.object,r.object));
  ck(scope,"no mathematical mutation or proof replay requested",m.no_proof_execution===true&&m.repository===bm.repository);
  ck(scope,"artifact identity finite positive",Number.isSafeInteger(c.artifact_id)&&c.artifact_id>0&&c.outer_archive.bytes>0&&c.package.bytes>0&&c.package.bytes<c.outer_archive.bytes);
  if(row.mode==="raw"){
   ck(scope,"raw object fits inherited64 chunks",Math.ceil(r.object.bytes/m.limits.chunk_bytes)===row.raw_chunk_count&&row.raw_chunk_count<=m.limits.maximum_chunks);
   ck(scope,"RAW_GIT qualification awaits actual transport",!Object.hasOwn(m,"output_transport")&&r.object.bytes<m.limits.tar_bytes);
  }else{
   const o={...bm.output_transport,maximum_decoded_bytes:r.object.bytes+1};
   ck(scope,"literal bounded zlib settings except exact decoded length",eq(m.output_transport,o)&&eq(constant(g.controller,"OUTPUT_TRANSPORT"),o));
   ck(scope,"compressed payload cap and chunk cap unchanged",o.maximum_payload_bytes===4194304&&m.limits.maximum_chunks===256&&m.limits.chunk_bytes===16384);
   ck(scope,"original raw object fits inherited16MiB tar cap",r.object.bytes<m.limits.tar_bytes&&m.limits.tar_bytes===16777216);
   ck(scope,"payload identity and count remain unclaimed before transport",row.raw_chunk_count===null&&!Object.hasOwn(m,"compressed_payload")&&!Object.hasOwn(m,"descriptor"));
  }
 }
 return{schema:"P196_ACCEPTED_FIVE_ORIGINAL_OBJECT_TRANSPORT_CHECKS_V1",comparisons:records.length,records,failures:records.filter(x=>!x.pass),qualification:"Pure static and exact immutable-data comparisons; no Python, payload acquisition, native execution or endpoint request."};
}
