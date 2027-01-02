function checkObservationOriginalTransports(inputs,H) {
 const checks=[],canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>canon(a)===canon(b),ok=(v,name)=>{checks.push({name,passed:v===true});if(v!==true)throw Error(name);};
 const outcome=JSON.parse(inputs.outcome.text),PASS="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS";
 ok(eq(H(inputs.outcome.text),inputs.outcome.identity),"complete original adoption identity");
 ok(outcome.status==="TWO_FULL_NATIVE_PASS_ONE_MEASURED_MEMORY_REJECTION"&&outcome.accepted.length===2,"exact original partial native outcome");
 ok(outcome.accepted_provider_recompiles===0&&outcome.accepted_provider_replays===0,"no accepted provider reproof in original outcome");
 for(const item of inputs.items){
  const row=item.row,r=JSON.parse(item.receipt.text),oldM=JSON.parse(item.basis.manifest.text),m=JSON.parse(item.manifest.text),delta=JSON.parse(item.delta.text),index=row.index;
  const tag="Part0"+index+" ";
  const val=name=>{const q=item.controller.text.match(new RegExp("^"+name+" = (.*)$","m"));if(!q)throw Error(tag+"constant "+name);return JSON.parse(q[1]);};
  ok(eq(H(item.receipt.text),row.receipt),tag+"complete original receipt identity");
  ok(eq(H(r.exact_source_utf8),row.source)&&eq(r.source,row.source)&&eq(r.source_after,row.source),tag+"exact accepted source bytes");
  ok(r.module===row.module&&eq(r.object,row.object),tag+"exact accepted module and object");
  ok(r.status===PASS&&r.verification_status===PASS&&r.invocations===1,tag+"one original full native entry");
  ok(r.source_commit===row.original_head&&r.compile_carrier.run===String(row.original_run)&&r.compile_carrier.head===row.original_head,tag+"actual original run/head");
  ok(row.original_run===outcome.run&&row.original_job===outcome.job&&row.original_head===outcome.head,tag+"original job adoption");
  ok(r.accepted_provider_compiles===0&&r.accepted_provider_replays===0,tag+"literal original provider counters");
  ok(r.entry_kind===row.original_entry_kind&&r.entry_kind===(index===1?"FRESH_ORIGINAL_FIRST_COMPILATION":"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"),tag+"historical entry kind retained");
  for(const stage of ["compile","official_checker","imported_axiom_audit"])ok(r.stages[stage].exit_code===0&&r.stages[stage].wall_timeout===false,tag+"original "+stage+" PASS");
  ok(r.inline_axiom_audit.passed===true&&r.imported_axiom_audit.passed===true&&r.imported_api_type_checks.passed===true,tag+"original accepted audit checks");
  ok(r.expected_public_theorem_audits===0&&r.expected_imported_axiom_reports===0&&r.expected_existing_api_type_checks.length===[44,72][index-1],tag+"prefix scope zero axiom reports and exact full types");
  const adopted=outcome.accepted.find(x=>x.module===r.module);
  ok(adopted&&eq(adopted.source,row.source)&&eq(adopted.object,row.object)&&eq(adopted.receipt,row.receipt)&&eq(adopted.compile_carrier,r.compile_carrier),tag+"complete original accepted row");
  for(const name of ["artifact_id","artifact_name","outer_archive","package","package_member"])ok(eq(row[name],r.compile_carrier[name]),tag+"original carrier "+name);
  ok(r.compile_carrier.transport.exit_code===0&&r.compile_carrier.transport.wall_timeout===false&&r.compile_carrier.immutable_overwrite===false,tag+"original immutable compile carrier");
  ok(row.object_member==="object/"+r.module.replaceAll(".","/")+".olean"&&row.source_member==="source/"+r.module.replaceAll(".","/")+".lean",tag+"unique exact module members");
  ok(eq(H(item.controller.text),m.controller)&&eq(H(item.workflow.text),m.workflow),tag+"complete current executable identities");
  ok(m.status==="PREPARED_PENDING_DISTINCT_ROOT_TRANSPORT_REVIEW"&&m.distinct_root_review===null&&m.no_proof_execution===true,tag+"inert prepared review boundary");
  ok(eq(Object.keys(m).sort(),Object.keys(oldM).sort()),tag+"literal manifest field schema");
  const constants={PREFIX:row.prefix,WORKFLOW:row.workflow_path,ORIGINAL_RUN:row.original_run,ORIGINAL_HEAD:row.original_head,ARTIFACT_ID:row.artifact_id,ARTIFACT_NAME:row.artifact_name,OUTER:row.outer_archive,PACKAGE:row.package,OBJECT:row.object,SOURCE:row.source,ORIGINAL_RECEIPT:row.receipt,ROOT_ADOPTION:row.adoption,PACKAGE_MEMBER:row.package_member,OBJECT_MEMBER:row.object_member,SOURCE_MEMBER:row.source_member};
  for(const[n,v]of Object.entries(constants))ok(eq(val(n),v),tag+"exact current constant "+n);
  for(const[k,v]of Object.entries({repository:"taco-jpg/p196-algorithm",prefix:row.prefix,workflow_path:row.workflow_path,original_run:row.original_run,original_head:row.original_head,artifact_id:row.artifact_id,artifact_name:row.artifact_name,outer_archive:row.outer_archive,package:row.package,package_member:row.package_member,object:row.object,object_member:row.object_member,source:row.source,original_receipt:row.receipt,root_adoption:row.adoption}))ok(eq(m[k],v),tag+"manifest constant join "+k);
  ok(eq(val("LIMITS"),oldM.limits)&&eq(m.limits,oldM.limits),tag+"all resource/request/archive/chunk caps unchanged");
  ok(eq(m.allowed_members,[row.source_member,"compile_receipt.json","compile.stdout.txt","compile.stderr.txt",row.object_member].sort()),tag+"exact five-member set");
  ok(item.controller.text.slice(0,item.controller.text.indexOf("PREFIX = "))===item.basis.controller.text.slice(0,item.basis.controller.text.indexOf("PREFIX = ")),tag+"imports and REPO literal");
  ok(item.controller.text.slice(item.controller.text.indexOf("FRAME_PREFIX = "))===item.basis.controller.text.slice(item.basis.controller.text.indexOf("FRAME_PREFIX = ")),tag+"all Python bodies and runtime tail literal");
  ok([...item.controller.text.matchAll(/^\s*def \w+\(/gm)].length===14,tag+"fourteen inherited definitions including redirect method");
  ok(delta.controller_spans.length===1&&eq(delta.basis_controller,item.basis.controller.identity)&&eq(delta.current_controller,item.controller.identity),tag+"one exact constant-block delta");
  const span=delta.controller_spans[0];
  ok(item.basis.controller.text.split(span.before).length===2&&item.basis.controller.text.replace(span.before,span.after)===item.controller.text,tag+"exact forward controller reconstruction");
  ok(item.controller.text.split(span.after).length===2&&item.controller.text.replace(span.after,span.before)===item.basis.controller.text,tag+"exact inverse controller reconstruction");
  let wf=item.basis.workflow.text;for(const e of delta.workflow_substitutions)wf=wf.replaceAll(e.before,e.after);
  ok(wf===item.workflow.text,tag+"workflow is exact namespace/display substitution");
  for(const e of [...delta.workflow_substitutions].reverse())wf=wf.replaceAll(e.after,e.before);
  ok(wf===item.basis.workflow.text,tag+"inverse workflow reconstruction");
  ok(item.workflow.text.includes(row.prefix+"/ACTIVATE.json")&&item.workflow.text.includes("run: python3 "+row.prefix+"/transport.py")&&item.workflow.text.includes("/"+row.workflow_path)&&!item.workflow.text.includes("workflow_dispatch"),tag+"single ACTIVATE-only workflow paths");
  ok(item.workflow.text.includes("timeout-minutes: 6")&&item.workflow.text.includes("contents: read")&&item.workflow.text.includes("actions: read")&&!item.workflow.text.includes("write"),tag+"workflow runtime/permission guard");
  ok(m.limits.http_requests===4&&m.limits.wall_seconds===180&&m.limits.address_space_bytes===536870912&&m.limits.chunk_bytes===16384,tag+"four requests and unchanged180s512MiB");
  if(index===1){ok(row.mode==="RAW_GIT"&&row.raw_chunk_count===61&&row.raw_last_chunk_bytes===14416&&m.limits.maximum_chunks===64,tag+"exact61 RAW chunks fit64");
   ok(row.object.bytes===60*16384+14416&&row.object.bytes<m.limits.tar_bytes,tag+"exact RAW count and inherited archive bound");
   ok(!("output_transport" in m),tag+"RAW manifest schema unchanged");
  }else{
   ok(row.mode==="BOUNDED_ZLIB_GIT"&&row.raw_chunk_count===205&&row.raw_chunk_count>64,tag+"RAW64 unsuitable; existing compressed protocol selected");
   ok(eq(val("OUTPUT_TRANSPORT"),row.output_transport)&&eq(m.output_transport,row.output_transport),tag+"exact compressed protocol constant");
   const fixed={...row.output_transport};fixed.maximum_decoded_bytes=oldM.output_transport.maximum_decoded_bytes;
   ok(eq(fixed,oldM.output_transport)&&row.output_transport.maximum_decoded_bytes===row.object.bytes+1,tag+"only exact object-size sentinel changed");
   ok(m.limits.maximum_chunks===256&&m.limits.tar_bytes===16777216&&row.output_transport.maximum_payload_bytes===4194304,tag+"existing compressed4MiB256-chunk bounds unchanged");
   ok(row.compressed_payload_identity===null&&row.compressed_chunk_count===null&&row.raw_Git_availability_asserted===false,tag+"no future payload identity or raw Git availability invented");
  }
 }
 return{schema:"P196_OBSERVATION_TWO_ORIGINAL_OBJECT_TRANSPORT_CHECKS_V1",status:"PASS",comparisons:checks.length,checks,Python_execution:"UNEXECUTED",original_endpoints:0,artifact_payload_acquisitions:0,native_proof_actions:0};
}
