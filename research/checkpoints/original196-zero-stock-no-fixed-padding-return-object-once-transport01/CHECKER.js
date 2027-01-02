function checkZeroStockTransport(inputs,H) {
 const checks=[],canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>canon(a)===canon(b),ok=(v,name)=>{checks.push({name,passed:v===true});if(v!==true)throw Error(name);};
 const PASS="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS";
 ok(inputs.items.length===1,"exact one accepted ZeroStock object");
 ok(inputs.items[0].row.source.git_blob==="11f6fbdeec44c08355439b76902144ae1b8926fa"&&inputs.items[0].row.object.git_blob==="1ee6539cb169c73363e9c41b6b92b25b7d682e13","exact accepted repaired source and original object");
 ok(eq(inputs.items.map(x=>x.row.mode),["RAW_GIT"]),"existing executed RAW selection");
 for(const item of inputs.items){
  const row=item.row,r=JSON.parse(item.receipt.text),oldM=JSON.parse(item.basis.manifest.text),m=JSON.parse(item.manifest.text),delta=JSON.parse(item.delta.text),index=row.index;
  const tag=row.key+" ",outcome=JSON.parse(item.adoption.text),success=JSON.parse(item.basis.success.text);
  for(const [n,x] of Object.entries({adoption:item.adoption,controller:item.controller,workflow:item.workflow,manifest:item.manifest,delta:item.delta,...Object.fromEntries(Object.entries(item.basis).map(([k,v])=>["basis_"+k,v]))}))ok(eq(H(x.text),x.identity),tag+n+" full UTF8 identity");
  ok(eq(row.adoption,item.adoption.identity)&&eq(outcome.original_receipt,row.receipt)&&outcome.status==="ACCEPTED_EXACT_ORIGINAL_SOURCE_KERNEL_AND_IMPORTED_TYPES",tag+"Root exact original full acceptance");
  ok(eq(oldM.controller,item.basis.controller.identity)&&eq(oldM.workflow,item.basis.workflow.identity)&&eq(oldM.distinct_root_review,item.basis.review.identity)&&oldM.status==="ROOT_FROZEN_FOR_ONE_TRANSPORT",tag+"actual executed frozen basis");
  ok(eq(success.manifest,item.basis.manifest.identity)&&eq(success.controller,item.basis.controller.identity)&&success.status===(row.mode==="RAW_GIT"?"EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION":"EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION"),tag+"actual successful DATA basis");
  ok(success.compiler_invocations===0&&success.checker_invocations===0&&success.source_entries===0&&success.provider_rebuilds===0,tag+"basis DATA-only counters");
  const val=name=>{const q=item.controller.text.match(new RegExp("^"+name+" = (.*)$","m"));if(!q)throw Error(tag+"constant "+name);return JSON.parse(q[1]);};
  ok(eq(H(item.receipt.text),row.receipt),tag+"complete original receipt identity");
  ok(eq(H(r.exact_source_utf8),row.source)&&eq(r.source,row.source)&&eq(r.source_after,row.source),tag+"exact accepted source bytes");
  ok(r.module===row.module&&eq(r.object,row.object),tag+"exact accepted module and object");
  ok(r.status===PASS&&r.verification_status===PASS&&r.invocations===1,tag+"one original full native entry");
  ok(r.source_commit===row.original_head&&r.compile_carrier.run===String(row.original_run)&&r.compile_carrier.head===row.original_head,tag+"actual original run/head");
  ok(String(row.original_run)===String(outcome.original_run)&&row.original_job===outcome.original_job&&row.original_head===outcome.original_head,tag+"original job adoption");
  ok(r.accepted_provider_compiles===0&&r.accepted_provider_replays===0,tag+"literal original provider counters");
  const e=r.original_entry,b=e.binding;
  ok(Object.keys(b).length===31&&eq(H(JSON.stringify(b,null,2)+"\n"),e.binding_identity)&&eq(e.binding_identity,outcome.binding)&&eq(row.original_binding,e.binding_identity),tag+"complete original 31-field fresh binding");
  ok(String(b.run_id)===String(row.original_run)&&b.job_id===row.original_job&&b.head===row.original_head&&eq(b.source,row.source)&&b.max_original_compiler_entries===1,tag+"exact original source/run authority");
  ok(b.global_entry_path==="research/checkpoints/ffba-left-tail-verified52/original_source_entries/"+row.source.git_blob+".json"&&e.binding_path===b.global_entry_path&&e.commit===outcome.binding_commit,tag+"original global path and creation");
  ok(eq(outcome.manifest,b.manifest)&&eq(outcome.controller,b.controller)&&eq(r.input_manifest,b.manifest),tag+"original manifest/controller");
  const admissions=outcome.raw_admission.entries.filter(x=>x.source_git_blob===row.source.git_blob);
  ok(admissions.length===1&&eq(admissions[0],e.creation_authority.original_connector_record)&&eq(admissions[0].request.content_identity,e.binding_identity)&&admissions[0].request.sha_argument_supplied===false&&admissions[0].response.commit_sha===e.commit,tag+"complete original create-only admission");
  for(const stage of ["compile","official_checker","imported_axiom_audit"])ok(r.stages[stage].exit_code===0&&r.stages[stage].wall_timeout===false,tag+"original "+stage+" PASS");
  ok(r.inline_axiom_audit.passed===true&&r.imported_axiom_audit.passed===true&&r.imported_api_type_checks.passed===true,tag+"original accepted audit checks");
  ok(r.expected_public_theorem_audits===[2][index-1]&&r.expected_imported_axiom_reports===r.expected_public_theorem_audits&&r.expected_existing_api_type_checks.length===[4][index-1],tag+"exact original full-type and axiom scope");
  ok(row.full_imported_type_count===r.imported_api_type_checks.names.length&&row.inline_axiom_reports===r.inline_axiom_audit.reports.length&&row.imported_axiom_reports===r.imported_axiom_audit.reports.length,tag+"exact metadata vectors");
  const processFields=["argv","cwd","pid","exit_code","wall_timeout","elapsed_seconds","stdout_identity","stderr_identity"];
  ok(eq(Object.keys(outcome.processes).sort(),["compile","official_checker","imported_axiom_audit"].sort()),tag+"exact Root process summaries");
  for(const stage of ["compile","official_checker","imported_axiom_audit"]){
   ok(eq(Object.keys(outcome.processes[stage]).sort(),[...processFields].sort())&&eq(outcome.processes[stage],Object.fromEntries(processFields.map(k=>[k,r.stages[stage][k]]))),tag+"exact eight-field Root "+stage+" projection");
   ok(r.stages[stage].status==="COLLECTED"&&r.stages[stage].process_created===true&&eq(H(r.stages[stage].stdout),r.stages[stage].stdout_identity)&&eq(H(r.stages[stage].stderr),r.stages[stage].stderr_identity),tag+"complete original "+stage+" streams");
  }
  ok(eq(outcome.inline_axioms,r.inline_axiom_audit)&&eq(outcome.imported_axioms,r.imported_axiom_audit)&&eq(outcome.imported_type_checks,r.imported_api_type_checks),tag+"complete original audit schemas");
  ok(outcome.module===r.module&&eq(outcome.source,row.source)&&eq(outcome.object,row.object)&&eq(outcome.original_receipt,row.receipt)&&eq(outcome.compile_carrier,r.compile_carrier)&&eq(outcome.final_carrier,r.final_carrier),tag+"complete original accepted source and carriers");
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
  if(row.mode==="RAW_GIT"){ok(row.raw_chunk_count===Math.ceil(row.object.bytes/16384)&&row.raw_chunk_count<=64&&row.raw_last_chunk_bytes===(row.object.bytes-1)%16384+1&&m.limits.maximum_chunks===64,tag+"exact RAW chunks fit64");
   ok(row.object.bytes===(row.raw_chunk_count-1)*16384+row.raw_last_chunk_bytes&&row.object.bytes<m.limits.tar_bytes,tag+"exact RAW count and inherited archive bound");
   ok(!("output_transport" in m),tag+"RAW manifest schema unchanged");
  }else{
   ok(row.mode==="BOUNDED_ZLIB_GIT"&&row.raw_chunk_count===Math.ceil(row.object.bytes/16384)&&row.raw_chunk_count>64,tag+"RAW64 unsuitable; existing compressed protocol selected");
   ok(eq(val("OUTPUT_TRANSPORT"),row.output_transport)&&eq(m.output_transport,row.output_transport),tag+"exact compressed protocol constant");
   const fixed={...row.output_transport};fixed.maximum_decoded_bytes=oldM.output_transport.maximum_decoded_bytes;
   ok(eq(fixed,oldM.output_transport)&&row.output_transport.maximum_decoded_bytes===row.object.bytes+1,tag+"only exact object-size sentinel changed");
   ok(m.limits.maximum_chunks===256&&m.limits.tar_bytes===16777216&&row.output_transport.maximum_payload_bytes===4194304,tag+"existing compressed4MiB256-chunk bounds unchanged");
   ok(row.compressed_payload_identity===null&&row.compressed_chunk_count===null&&row.raw_Git_availability_asserted===false,tag+"no future payload identity or raw Git availability invented");
  }
 }
 return{schema:"P196_ZERO_STOCK_ORIGINAL_OBJECT_TRANSPORT_CHECKS_V1",status:"PASS",comparisons:checks.length,checks,Python_execution:"UNEXECUTED",original_endpoints:0,artifact_payload_acquisitions:0,native_proof_actions:0};
}
