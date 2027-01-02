(function checkCausalSupportTransport(i,H) {
 const results=[],q=(n,...v)=>results.push({name:n,passed:v.every(x=>x===true)}),canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}",eq=(a,b)=>canon(a)===canon(b);
 const t=JSON.parse(i.target),m=JSON.parse(i.manifest),bm=JSON.parse(i.basis_manifest),rawm=JSON.parse(i.raw_basis_manifest),r=JSON.parse(i.receipt),a=JSON.parse(i.adoption),d=JSON.parse(i.delta);
 const constant=(s,k)=>{const matches=[...s.matchAll(new RegExp("^"+k+" = ([^\\n]+)$","gm"))];if(matches.length!==1)throw Error("Constant "+k);return JSON.parse(matches[0][1]);};
 const expected={PREFIX:t.prefix,WORKFLOW:t.workflow_path,ORIGINAL_RUN:t.original_run,ORIGINAL_HEAD:t.original_head,ARTIFACT_ID:t.artifact_id,ARTIFACT_NAME:t.artifact_name,
  OUTER:t.outer_archive,PACKAGE:t.package,OBJECT:t.object,SOURCE:t.source,ORIGINAL_RECEIPT:t.receipt,ROOT_ADOPTION:t.adoption,PACKAGE_MEMBER:t.package_member,OBJECT_MEMBER:t.object_member,SOURCE_MEMBER:t.source_member,
  LIMITS:bm.limits,OUTPUT_TRANSPORT:t.output_transport};
 for(const[k,v]of Object.entries(expected))q("constant."+k,eq(constant(i.controller,k),v));
 q("constant.repo",constant(i.controller,"REPO")==="taco-jpg/p196-algorithm");
 q("source.acceptedIdentity",eq(H(i.receipt),t.receipt),eq(H(i.adoption),t.adoption),eq(H(r.exact_source_utf8),t.source),eq(r.source,t.source),eq(r.source_after,t.source),eq(a.accepted.source,t.source));
 q("source.exactModule",r.module===t.module,a.accepted.module===t.module,t.module==="P196.VerticalStack.PrebadgeCausalSupport",t.source.git_blob==="fd1088211e103ef6515b33f4a6dbf776a8517bca");
 q("object.acceptedIdentity",eq(t.object,r.object),eq(t.object,a.accepted.object),t.object.git_blob==="b85f91baf857030619c991c027aeb348a5ca1fa4",t.object.bytes===2203464,t.object.sha256==="3dabddca7afaf9454fc5c2bcefacea20484e94f65a5280e713064f35018d3dee");
 q("origin.once",r.invocations===1,r.original_entry.source_invocations===0,r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",r.verification_status===r.status);
 q("origin.run",Number.isInteger(t.original_run),t.original_run===53246815478,t.original_run===a.run,r.original_entry.binding.run_id===String(t.original_run),r.source_commit===t.original_head,a.head===t.original_head);
 q("origin.job",t.original_job===164894691723,t.original_job===a.job,r.original_entry.binding.job_id===t.original_job);
 q("origin.threeGates",eq(Object.keys(r.stages).sort(),["compile","official_checker","imported_axiom_audit"].sort()),Object.values(r.stages).every(s=>s.status==="COLLECTED"&&s.process_created===true&&s.exit_code===0&&s.wall_timeout===false));
 q("origin.audit17",r.inline_axiom_audit.passed===true,r.imported_axiom_audit.passed===true,r.inline_axiom_audit.expected.length===17,r.imported_axiom_audit.expected.length===17,a.accepted.audits===17);
 q("origin.sameObject",r.provider_source_objects_unchanged===true,r.object_versions.every(x=>eq(x.identity,t.object)),eq(r.runtime_integrity_before,r.runtime_integrity_after));
 q("origin.noRebuild",r.accepted_provider_compiles===0,r.accepted_provider_replays===0);
 const carrier=r.compile_carrier;
 for(const[k,key]of [["artifact_id","artifact_id"],["artifact_name","artifact_name"],["outer_archive","outer_archive"],["package","package"],["package_member","package_member"]])
  q("artifact."+k,eq(t[k],carrier[key]),eq(t[k],a.accepted.compile_carrier[key]));
 q("artifact.runHead",carrier.run===String(t.original_run),carrier.head===t.original_head,carrier.immutable_overwrite===false,carrier.transport.exit_code===0,carrier.transport.wall_timeout===false);
 q("artifact.exactID",t.artifact_id===18445181464,t.package.git_blob==="ecc4036afea92b48758d4580e2d3f5daf715dbbb");
 q("artifact.exactZip",t.outer_archive.bytes===774771,t.outer_archive.sha256==="ff735cb49b23fe0fc709a52ae5243d2586be5cc9a1fb151069db120f6020d4ee",t.package.bytes===774609);
 q("archive.members",t.object_member==="object/"+t.module.replaceAll(".","/")+".olean",t.source_member==="source/"+t.module.replaceAll(".","/")+".lean",t.package_member==="target001-compile.tar.gz",
  eq(m.allowed_members,["compile.stderr.txt","compile.stdout.txt","compile_receipt.json",t.object_member,t.source_member].sort()));
 q("manifest.schema",m.schema===bm.schema,eq(Object.keys(m).sort(),Object.keys(bm).sort()),m.status==="PREPARED_FOR_ROOT_REVIEW_NO_TRANSPORT",m.distinct_root_review===null,m.no_proof_execution===true);
 q("manifest.identities",eq(m.controller,H(i.controller)),eq(m.workflow,H(i.workflow)));
 for(const k of ["prefix","workflow_path","original_run","original_head","artifact_id","artifact_name","outer_archive","package","package_member","object","object_member","source","output_transport"])
  q("manifest."+k,eq(m[k],t[k]));
 q("manifest.receipts",eq(m.original_receipt,t.receipt),eq(m.root_adoption,t.adoption));
 q("limits.literal",eq(m.limits,bm.limits),eq(t.limits,bm.limits),constant(i.controller,"LIMITS")&&eq(constant(i.controller,"LIMITS"),bm.limits));
 q("limits.requests",m.limits.http_requests===4,m.limits.signed_redirects===1,m.limits.http_seconds===20,m.limits.metadata_bytes===1048576);
 q("limits.resource",m.limits.wall_seconds===180,m.limits.cpu_seconds===60,m.limits.address_space_bytes===536870912,m.limits.tar_bytes===16777216,m.limits.members===16);
 q("limits.chunk",m.limits.chunk_bytes===16384,m.limits.maximum_chunks===256,t.output_transport.maximum_payload_bytes===4194304,
  t.output_transport.maximum_payload_bytes===m.limits.chunk_bytes*m.limits.maximum_chunks);
 q("limits.rawRejected",rawm.limits.maximum_chunks===64,rawm.limits.chunk_bytes===16384,Math.ceil(t.object.bytes/rawm.limits.chunk_bytes)===135,t.raw_template_capacity.admitted===false);
 q("limits.exactDecodedSentinel",t.output_transport.maximum_decoded_bytes===t.object.bytes+1,t.output_transport.kind==="BOUNDED_ZLIB_GIT",
  t.output_transport.algorithm==="zlib",t.output_transport.level===9,t.output_transport.wbits===15);
 q("pending.actualPayload",t.compressed_payload_identity===null,t.compressed_descriptor_identity===null,t.compressed_chunk_count===null);
 const e=d.spans[0];q("delta.one",d.spans.length===1,i.basis_controller.slice(e.start,e.end)===e.before);
 q("delta.forward",i.basis_controller.slice(0,e.start)+e.after+i.basis_controller.slice(e.end)===i.controller);
 q("delta.inverse",i.controller.slice(0,e.start)+e.before+i.controller.slice(e.start+e.after.length)===i.basis_controller);
 q("delta.onlyConstants",e.before.startsWith("PREFIX = "),e.after.startsWith("PREFIX = "),!/^def |^class /m.test(e.before),!/^def |^class /m.test(e.after),i.controller.slice(i.controller.indexOf("FRAME_PREFIX = "))===i.basis_controller.slice(i.basis_controller.indexOf("FRAME_PREFIX = ")));
 const funcs=s=>{const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(ms.map((m,j)=>[m[1],s.slice(m.index,j+1<ms.length?ms[j+1].index:s.length)]));},fs=funcs(i.controller),old=funcs(i.basis_controller);
 q("bodies.sameNames",eq(Object.keys(fs),Object.keys(old)));
 for(const n of Object.keys(fs))q("body.literal."+n,fs[n]===old[n]);
 q("archive.bounded",i.controller.includes('decoder.decompress(package, LIMITS["tar_bytes"] + 1)'),i.controller.includes('decoder.unused_data == b"" and decoder.unconsumed_tail == b""'),
  i.controller.includes('len(members) == 5'),i.controller.includes('stream = archive.extractfile(match[0])'));
 q("object.hashBeforeCompression",i.controller.indexOf('exact(raw, OBJECT, "raw_object_identity")')<i.controller.indexOf('payload = zlib.compress'),i.controller.includes('require(decoded == raw, "compressed_roundtrip_bytes")'));
 q("transport.noExecutionImports",!/^import (?:subprocess|socket)\b/m.test(i.controller),!i.controller.includes("Popen("),!i.controller.includes("exec("),!i.controller.includes("eval("));
 q("transport.readOnly",i.controller.includes('method="GET"'),i.controller.includes('"authorization_on_signed_host"'),i.controller.includes('"second_signed_redirect_forbidden"'),i.controller.includes('"request_retries": 0'));
 q("workflow.literalAdaptation",i.workflow===i.basis_workflow.replaceAll(bm.prefix,t.prefix).replaceAll(bm.prefix.split("/").at(-1),t.prefix.split("/").at(-1)).replaceAll("StageThirtyThreeCompactMachine","PrebadgeCausalSupport"));
 q("workflow.limits",i.workflow.includes("timeout-minutes: 6"),i.workflow.includes("contents: read"),i.workflow.includes("actions: read"),i.workflow.includes("cancel-in-progress: false"));
 q("workflow.onlyActivation",i.workflow.includes(t.prefix+"/ACTIVATE.json"),!i.workflow.includes("workflow_dispatch"),!i.workflow.includes("schedule:"));
 const act=JSON.parse(i.activation_template);
 q("activation.inert",eq(Object.keys(act),["schema","repository","branch","static_parent","manifest","max_attempts","read_original_artifact_once","object"]),act.static_parent===null,act.manifest===null,act.max_attempts===1,act.read_original_artifact_once===true,eq(act.object,t.object));
 q("decoder.exact",H(i.decoder).git_blob==="7862a806a61658516d8cde10d6ff8b21dd534922",i.decoder.includes("function zlibTransport(log,row,frozen,actual)"),i.decoder.includes("!Array.isArray(receipt.requests)||receipt.requests.length!==4"));
 return{schema:"P196_CAUSAL_SUPPORT_TRANSPORT_STATIC_CHECKS_V1",checks:results.length,passed:results.filter(x=>x.passed).length,failures:results.filter(x=>!x.passed),literal_declarations:Object.keys(fs),results,
  qualification:"Pure JavaScript parameter, actual saved receipt, exact delta, source and template comparisons only. No archive/object payload acquired, no Python or transport executed, no source entry or ref mutation."};
})
