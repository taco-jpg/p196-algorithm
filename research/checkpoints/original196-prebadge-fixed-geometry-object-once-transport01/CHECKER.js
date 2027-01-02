(function checkGeometryTransport(i,H) {
 const results=[],q=(n,...v)=>results.push({name:n,passed:v.every(x=>x===true)}),canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}",eq=(a,b)=>canon(a)===canon(b);
 const t=JSON.parse(i.target),m=JSON.parse(i.manifest),bm=JSON.parse(i.basis_manifest),r=JSON.parse(i.receipt),a=JSON.parse(i.adoption),d=JSON.parse(i.delta);
 const constant=(s,k)=>{const ms=[...s.matchAll(new RegExp("^"+k+" = ([^\\n]+)$","gm"))];if(ms.length!==1)throw Error("Constant "+k);return JSON.parse(ms[0][1]);};
 const constants={PREFIX:t.prefix,WORKFLOW:t.workflow_path,ORIGINAL_RUN:t.original_run,ORIGINAL_HEAD:t.original_head,ARTIFACT_ID:t.artifact_id,ARTIFACT_NAME:t.artifact_name,OUTER:t.outer_archive,PACKAGE:t.package,OBJECT:t.object,SOURCE:t.source,ORIGINAL_RECEIPT:t.receipt,ROOT_ADOPTION:t.adoption,PACKAGE_MEMBER:t.package_member,OBJECT_MEMBER:t.object_member,SOURCE_MEMBER:t.source_member,LIMITS:bm.limits};
 for(const[k,v]of Object.entries(constants))q("constant."+k,eq(constant(i.controller,k),v));
 q("constant.repo",constant(i.controller,"REPO")===t.repository,t.repository==="taco-jpg/p196-algorithm");
 q("origin.records",eq(H(i.receipt),t.receipt),eq(H(i.adoption),t.adoption),eq(a.Geometry.receipt,t.receipt));
 q("source.accepted",eq(H(r.exact_source_utf8),t.source),eq(r.source,t.source),eq(r.source_after,t.source),eq(a.Geometry.Root_checks.source,t.source),
 t.source.git_blob==="4cb534806f1a87b85b8fdaadb65d73cf547875f7",t.source.bytes===53211);
 q("source.module",r.module===t.module,a.Geometry.Root_checks.module===t.module,t.module==="P196.VerticalStack.PrebadgeFixedGeometry");
 q("object.accepted",eq(r.object,t.object),eq(a.Geometry.Root_checks.object,t.object),t.object.git_blob==="5b78695071c8f72598f48129b5727e82a0891541",t.object.bytes===738016,t.object.sha256==="aadb92b9d8960034ad1c451b2c6226800afa51bcb1375211a69609510e03ee2b");
 q("origin.once",r.invocations===1,r.original_entry.source_invocations===0,r.status===r.verification_status,r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",a.schema==="P196_ROOT_CURRENT8_ORIGINAL_GEOMETRY_PASS_OBSERVATION_OOM_V1",a.Geometry.status==="ORIGINAL_FULL_PASS");
 q("origin.run",t.original_run===53258409580,Number.isInteger(t.original_run),a.run===t.original_run,r.original_entry.binding.run_id===String(t.original_run));
 q("origin.head",t.original_head==="ba96a36ff36ec6172ab1db0a954eba2680c94753",a.head===t.original_head,r.source_commit===t.original_head,r.original_entry.binding.head===t.original_head);
 q("origin.job",t.original_job===164931556571,a.job===t.original_job,r.original_entry.binding.job_id===t.original_job);
 q("origin.threeStages",eq(Object.keys(r.stages).sort(),["compile","official_checker","imported_axiom_audit"].sort()));
 for(const[name,stage]of Object.entries(r.stages)){
  q("stage."+name,stage.status==="COLLECTED",stage.process_created===true,stage.exit_code===0,stage.wall_timeout===false,stage.elapsed_seconds>=0&&stage.elapsed_seconds<=1200);
  q("stage."+name+".fullStreams",eq(H(stage.stdout),stage.stdout_identity),eq(H(stage.stderr),stage.stderr_identity));
 }

 const auditNamespace="Fusion196.VerticalStack.PrebadgeMacroCorrelation";
 const names=[...r.exact_source_utf8.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm)].map(x=>auditNamespace+"."+x[1]);
 q("origin.auditNamespace",r.exact_source_utf8.includes("\nnamespace "+auditNamespace+"\n"),r.exact_source_utf8.trimEnd().endsWith("end "+auditNamespace));
 q("origin.elevenAudits",names.length===11,r.expected_public_theorem_audits===11,r.expected_imported_axiom_reports===11,a.Geometry.Root_checks.inline_audits===11,a.Geometry.Root_checks.imported_audits===11);
 for (const kind of ["inline_axiom_audit","imported_axiom_audit"]) q("origin."+kind,r[kind].passed===true,eq(r[kind].expected,names),eq(r[kind].reports.map(x=>x.name),names),r[kind].reports.every(x=>x.axioms.every(v=>["propext","Quot.sound"].includes(v))));
 q("origin.reviewedDriver",eq(r.expected_existing_api_type_checks,[]),eq(r.imported_api_type_checks.names,[]),r.imported_api_type_checks.passed===true,r.imported_api_type_checks.command_template==="LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS",eq(H(r.imported_audit_source_utf8),r.imported_api_type_checks.source),eq([...r.imported_audit_source_utf8.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]),names));
 q("origin.cohortFailurePreserved",a.Observation.status==="ORIGINAL_COMPILE_REJECTED_OUT_OF_MEMORY",a.Observation.original_native_entries===1,a.Observation.usable_object===false,a.Observation.measured_diagnostic==="INTERNAL PANIC: out of memory",a.Observation.source.git_blob==="e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71",a.Observation.original_global_and_first_continuation_preserved===true);
 q("origin.Root37",a.Geometry.Root_checks.check_count===37,a.Geometry.Root_checks.checks.length===37,a.accepted_provider_replays===0);

 q("origin.importAndOriginalBinding",eq(r.imports,["P196.VerticalStack.PrebadgeCausalSupport"]),r.source_catalog_index===0,r.record_path==="targets/target001.json",r.original_entry.binding.module===t.module,eq(r.original_entry.binding.source,t.source),r.original_entry.binding.run_attempt===1);
 q("origin.compilePackageActuallyPublished",r.transport_status==="ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",r.compile_preserved_before_checker===true,eq(r.compile_carrier.transport.package,t.package),r.compile_carrier.transport.exit_code===0,r.compile_carrier.transport.wall_timeout===false);
 q("origin.officialSameModule",r.stages.official_checker.stdout==="replaying "+t.module+"\n",eq(r.stages.official_checker.argv.slice(1),["-v",t.module]));
 q("origin.typeDriverImports",r.imported_audit_source_utf8.startsWith("import "+t.module+"\n"),r.imported_axiom_audit.reports.length===11);

 q("origin.noRebuild",r.accepted_provider_compiles===0,r.accepted_provider_replays===0,r.provider_source_objects_unchanged===true);
 q("origin.sameObjectRuntime",r.object_versions.every(x=>eq(x.identity,t.object)),eq(r.runtime_integrity_before,r.runtime_integrity_after));
 for(const k of ["artifact_id","artifact_name","outer_archive","package","package_member"])q("artifact."+k,eq(t[k],r.compile_carrier[k]));
 q("artifact.origin",r.compile_carrier.run===String(t.original_run),r.compile_carrier.head===t.original_head,r.compile_carrier.immutable_overwrite===false,r.compile_carrier.transport.exit_code===0,r.compile_carrier.transport.wall_timeout===false);
 q("artifact.ID",t.artifact_id===18449418856,t.package.git_blob==="27cf9bca838a52b64a18e55b950febdbfbf6f6ea");
 q("artifact.zip",t.outer_archive.bytes===236122,t.outer_archive.sha256==="1ef37b5ffab22ec114d75cf9bee34c3e3726f533a348c15b4ba5844fb0562f8b",t.package.bytes===235960);
 q("archive.members",t.object_member==="object/"+t.module.replaceAll(".","/")+".olean",t.source_member==="source/"+t.module.replaceAll(".","/")+".lean",t.package_member==="target001-compile.tar.gz",eq(m.allowed_members,["compile.stderr.txt","compile.stdout.txt","compile_receipt.json",t.object_member,t.source_member].sort()));
 q("manifest.schema",m.schema===bm.schema,eq(Object.keys(m).sort(),Object.keys(bm).sort()),m.status==="PREPARED_FOR_ROOT_REVIEW_NO_TRANSPORT",m.distinct_root_review===null,m.no_proof_execution===true);
 q("manifest.identities",eq(m.controller,H(i.controller)),eq(m.workflow,H(i.workflow)));
 for(const k of ["prefix","workflow_path","original_run","original_head","artifact_id","artifact_name","outer_archive","package","package_member","object","object_member","source"])q("manifest."+k,eq(m[k],t[k]));
 q("manifest.receipts",eq(m.original_receipt,t.receipt),eq(m.root_adoption,t.adoption));
 q("limits.literal",eq(m.limits,bm.limits),eq(t.limits,bm.limits),eq(constant(i.controller,"LIMITS"),bm.limits));
 q("limits.requests",m.limits.http_requests===4,m.limits.signed_redirects===1,m.limits.http_seconds===20,m.limits.metadata_bytes===1048576);
 q("limits.resource",m.limits.wall_seconds===180,m.limits.cpu_seconds===60,m.limits.address_space_bytes===536870912,m.limits.tar_bytes===4194304,m.limits.members===16);
 q("limits.rawCapacity",m.limits.chunk_bytes===16384,m.limits.maximum_chunks===64,Math.ceil(t.object.bytes/16384)===46,t.raw_chunk_count===46,46<=64,t.last_chunk_bytes===736);
 q("pending.physical",t.physical_readback===null,t.transport_run===null);
 const e=d.spans[0];q("delta.one",d.spans.length===1,i.basis_controller.slice(e.start,e.end)===e.before,eq(d.before,H(i.basis_controller)),eq(d.after,H(i.controller)));
 q("delta.forward",i.basis_controller.slice(0,e.start)+e.after+i.basis_controller.slice(e.end)===i.controller);
 q("delta.inverse",i.controller.slice(0,e.start)+e.before+i.controller.slice(e.start+e.after.length)===i.basis_controller);
 q("delta.meaningfulLines",d.meaningful_line_span_count===14,d.meaningful_line_spans.length===14,eq(d.changed_constants,d.meaningful_line_spans.map(x=>x.name)));
 let rebuilt=i.basis_controller;for(const z of d.meaningful_line_spans.slice().reverse()){if(rebuilt.slice(z.start,z.end)!==z.before)throw Error("line before");rebuilt=rebuilt.slice(0,z.start)+z.after+rebuilt.slice(z.end);}q("delta.all14LineForward",rebuilt===i.controller);
 q("delta.constantBoundary",e.before.startsWith("PREFIX = "),e.after.startsWith("PREFIX = "),!/^def |^class /m.test(e.before),!/^def |^class /m.test(e.after),i.controller.slice(i.controller.indexOf("FRAME_PREFIX = "))===i.basis_controller.slice(i.basis_controller.indexOf("FRAME_PREFIX = ")));
 const funcs=s=>{const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(ms.map((x,j)=>[x[1],s.slice(x.index,j+1<ms.length?ms[j+1].index:s.length)]));},now=funcs(i.controller),old=funcs(i.basis_controller);
 q("bodies.names",eq(Object.keys(now),Object.keys(old)));for(const n of Object.keys(now))q("body.literal."+n,now[n]===old[n]);
 q("archive.bounded",i.controller.includes('decoder.decompress(package, LIMITS["tar_bytes"] + 1)'),i.controller.includes('decoder.unused_data == b"" and decoder.unconsumed_tail == b""'),i.controller.includes('len(members) == 5'),i.controller.includes('stream = archive.extractfile(match[0])'));
 q("transport.readOnly",i.controller.includes('method="GET"'),i.controller.includes('"authorization_on_signed_host"'),i.controller.includes('"second_signed_redirect_forbidden"'),i.controller.includes('"request_retries": 0'));
 q("transport.noExecution",!/^import (?:subprocess|socket)\b/m.test(i.controller),!i.controller.includes("Popen("),!i.controller.includes("exec("),!i.controller.includes("eval("));
 q("workflow.literal",i.workflow===i.basis_workflow.replaceAll(bm.prefix.split("/").at(-1),t.prefix.split("/").at(-1)).replaceAll("ThirdModElevenFibreThirtyNinePart01","PrebadgeFixedGeometry"));
 q("workflow.gates",i.workflow.includes("timeout-minutes: 6"),i.workflow.includes("contents: read"),i.workflow.includes("actions: read"),i.workflow.includes("cancel-in-progress: false"),i.workflow.includes(t.prefix+"/ACTIVATE.json"),!i.workflow.includes("workflow_dispatch"),!i.workflow.includes("schedule:"));
 const act=JSON.parse(i.activation_template);q("activation.inert",act.static_parent===null,act.manifest===null,act.max_attempts===1,act.read_original_artifact_once===true,eq(act.object,t.object));
 q("decoder.actualRowContract",t.raw_chunk_count===Math.ceil(t.object.bytes/16384),i.decoder.includes("begin.chunk_count!==row.raw_chunk_count"));
 q("decoder.exactCorrected",H(i.decoder).git_blob==="7862a806a61658516d8cde10d6ff8b21dd534922",i.decoder.includes("function rawTransport(log,row,frozen,actual)"),i.decoder.includes("!Array.isArray(receipt.requests)||receipt.requests.length!==4"));
 return{schema:"P196_GEOMETRY_RAW_TRANSPORT_CHECKS_V1",checks:results.length,passed:results.filter(x=>x.passed).length,failures:results.filter(x=>!x.passed),literal_declarations:Object.keys(now),results,
 qualification:"Actual saved PASS/source/object/carrier and immutable code comparisons. Pure JavaScript only; no Python/native, binary/archive, endpoint or ref action."};
})