(function checkH10PartTransport(i,H) {
 const results=[],q=(n,...v)=>results.push({name:n,passed:v.every(x=>x===true)}),canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}",eq=(a,b)=>canon(a)===canon(b);
 const t=JSON.parse(i.target),m=JSON.parse(i.manifest),bm=JSON.parse(i.basis_manifest),r=JSON.parse(i.receipt),a=JSON.parse(i.adoption),d=JSON.parse(i.delta);
 const constant=(s,k)=>{const ms=[...s.matchAll(new RegExp("^"+k+" = ([^\\n]+)$","gm"))];if(ms.length!==1)throw Error("Constant "+k);return JSON.parse(ms[0][1]);};
 const constants={PREFIX:t.prefix,WORKFLOW:t.workflow_path,ORIGINAL_RUN:t.original_run,ORIGINAL_HEAD:t.original_head,ARTIFACT_ID:t.artifact_id,ARTIFACT_NAME:t.artifact_name,OUTER:t.outer_archive,PACKAGE:t.package,OBJECT:t.object,SOURCE:t.source,ORIGINAL_RECEIPT:t.receipt,ROOT_ADOPTION:t.adoption,PACKAGE_MEMBER:t.package_member,OBJECT_MEMBER:t.object_member,SOURCE_MEMBER:t.source_member,LIMITS:bm.limits};
 for(const[k,v]of Object.entries(constants))q("constant."+k,eq(constant(i.controller,k),v));
 q("constant.repo",constant(i.controller,"REPO")===t.repository,t.repository==="taco-jpg/p196-algorithm");
 const expected={
  2:{source:"0c6439f9430276197b75b7cc83476517cce30a10",source_bytes:26000,object:"347e2162798598b8389b97f178a3c7505173d5ea",object_bytes:550272,object_sha:"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5",artifact:18451740927,package:"d72b4fd22c11903ede7b0f69518a25868c7b098a",driver:"6feac4081b56b35cf1516c34982faca00735d12f",types:42,chunks:34,last:9600,binding_fields:31,entry:"FRESH_ORIGINAL_FIRST_COMPILATION"},
  3:{source:"3273045eba04b7ea1e7e235ce3a6557a102c3d0b",source_bytes:16592,object:"c0d75e56e3eb1b61e01f404f77cae5a48df7a5f1",object_bytes:143240,object_sha:"14f816bda1333e37de203ee2dd789044bccd6c36b754d4c2ebefcf7b2b330716",artifact:18450539651,package:"27148d299c88d2d8ed6e168962819d514906ef2c",driver:"cf99444ad55920666ed859629d445064be18abdc",types:60,chunks:9,last:12168,binding_fields:36,entry:"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"}
 }[t.part];if(!expected)throw Error("Exact target part required");
 const accepted=a.targets.find(x=>x.module===t.module);if(!accepted)throw Error("Root adopted module missing");
 q("origin.records",eq(H(i.receipt),t.receipt),eq(H(i.adoption),t.adoption),eq(accepted.receipt,t.receipt),a.targets.length===2);
 q("source.accepted",eq(H(r.exact_source_utf8),t.source),eq(r.source,t.source),eq(r.source_after,t.source),eq(accepted.source,t.source),t.source.git_blob===expected.source,t.source.bytes===expected.source_bytes);
 q("source.module",r.module===t.module,accepted.module===t.module,t.module==="P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart0"+t.part);
 q("object.accepted",eq(r.object,t.object),eq(accepted.object,t.object),t.object.git_blob===expected.object,t.object.bytes===expected.object_bytes,t.object.sha256===expected.object_sha);
 q("origin.once",r.invocations===1,r.original_entry.source_invocations===0,r.status===r.verification_status,r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",a.status==="TWO_FULL_NATIVE_PASS_STRUCTURAL_PREFIXES");
 q("origin.run",t.original_run===53261967487,Number.isInteger(t.original_run),a.run===t.original_run,r.original_entry.binding.run_id===String(t.original_run));
 q("origin.head",t.original_head==="e96851ddb4226b8eac6f911dfb5a90324e5f6d70",a.head===t.original_head,r.source_commit===t.original_head,r.original_entry.binding.head===t.original_head);
 q("origin.job",t.original_job===164942825737,a.job===t.original_job,r.original_entry.binding.job_id===t.original_job);
 q("origin.manifest",eq(r.input_manifest,a.frozen_manifest),r.original_entry.binding.run_attempt===1);
 q("origin.threeStages",eq(Object.keys(r.stages).sort(),["compile","official_checker","imported_axiom_audit"].sort()));
 for(const[name,stage]of Object.entries(r.stages)){
  q("stage."+name,stage.status==="COLLECTED",stage.process_created===true,stage.exit_code===0,stage.wall_timeout===false,stage.elapsed_seconds>=0&&stage.elapsed_seconds<=1200);
  q("stage."+name+".fullStreams",eq(H(stage.stdout),stage.stdout_identity),eq(H(stage.stderr),stage.stderr_identity));
 }
 q("origin.zeroAxiomReports",r.inline_axiom_audit.passed===true,r.imported_axiom_audit.passed===true,
 eq(r.inline_axiom_audit.expected,[]),eq(r.inline_axiom_audit.reports,[]),eq(r.imported_axiom_audit.expected,[]),eq(r.imported_axiom_audit.reports,[]),
 r.expected_public_theorem_audits===0,r.expected_imported_axiom_reports===0,t.original_inline_axiom_reports===0,t.original_imported_axiom_reports===0);
 q("origin.completeTypedDriver",eq(r.expected_existing_api_type_checks,r.imported_api_type_checks.names),
 r.imported_api_type_checks.names.length===expected.types,r.imported_api_type_checks.passed===true,r.imported_api_type_checks.command_template==="LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_ZERO_AXIOM_REPORTS",
 eq(H(r.imported_audit_source_utf8),r.imported_api_type_checks.source),r.imported_api_type_checks.source.git_blob===expected.driver,
 (r.imported_audit_source_utf8.match(/^example\b/gm)||[]).length===expected.types,
 (r.imported_audit_source_utf8.match(/^#print axioms /gm)||[]).length===0,t.original_type_assertions===expected.types);
 q("origin.importAndCurrentBinding",eq(r.imports,["P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart0"+(t.part-1)]),r.source_catalog_index===t.part-2,r.record_path==="targets/target00"+(t.part-1)+".json",r.original_entry.binding.module===t.module,eq(r.original_entry.binding.source,t.source),Object.keys(r.original_entry.binding).length===expected.binding_fields,t.original_binding_fields===expected.binding_fields,r.entry_kind===expected.entry,t.original_entry_kind===expected.entry);
 q("origin.continuedHistoryPreserved",t.part===2||(
 eq(a.continued_source.source,t.source)&&a.continued_source.original_run_entries===0&&a.continued_source.current_entries===1&&a.continued_source.per_native_revalidations===3&&a.continued_source.recursive_continuation===false&&r.original_entry.original_run_source_invocations===0&&r.original_entry.maximum_total_selected_source_native_entries===1&&r.original_entry.recursive_continuation===false));
 q("origin.rootVerificationCounts",a.verification_counts.target_count===2,a.verification_counts.source_compiler_entries===2,a.verification_counts.official_checker_entries===2,a.verification_counts.imported_drivers===2,a.verification_counts.full_type_assertions===102,a.verification_counts.selected_public_axiom_reports===0,a.verification_counts.accepted_provider_compiles===0,a.verification_counts.accepted_provider_replays===0);
 q("origin.compilePackageActuallyPublished",r.transport_status==="ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",r.compile_preserved_before_checker===true,eq(r.compile_carrier.transport.package,t.package),r.compile_carrier.transport.exit_code===0,r.compile_carrier.transport.wall_timeout===false);
 q("origin.officialSameModule",r.stages.official_checker.stdout==="replaying "+t.module+"\n",eq(r.stages.official_checker.argv.slice(1),["-v",t.module]));
 q("origin.typeDriverImports",r.imported_audit_source_utf8.startsWith("import "+t.module+"\n"),r.imported_axiom_audit.reports.length===0);
 q("origin.noRebuild",r.accepted_provider_compiles===0,r.accepted_provider_replays===0,r.provider_source_objects_unchanged===true);
 q("origin.sameObjectRuntime",r.object_versions.length>=1,r.object_versions.every(x=>eq(x.identity,t.object)),eq(r.runtime_integrity_before,r.runtime_integrity_after));
 for(const k of ["artifact_id","artifact_name","outer_archive","package","package_member"])q("artifact."+k,eq(t[k],r.compile_carrier[k]),eq(t[k],accepted.compile_carrier[k]));
 q("artifact.fullAdoptedCarrier",eq(accepted.compile_carrier,r.compile_carrier),eq(accepted.final_carrier,r.final_carrier));
 q("artifact.origin",r.compile_carrier.run===String(t.original_run),r.compile_carrier.head===t.original_head,r.compile_carrier.immutable_overwrite===false,r.compile_carrier.transport.exit_code===0,r.compile_carrier.transport.wall_timeout===false);
 q("artifact.ID",t.artifact_id===expected.artifact,t.package.git_blob===expected.package);
 q("archive.members",t.object_member==="object/"+t.module.replaceAll(".","/")+".olean",t.source_member==="source/"+t.module.replaceAll(".","/")+".lean",t.package_member==="target00"+(t.part-1)+"-compile.tar.gz",eq(m.allowed_members,["compile.stderr.txt","compile.stdout.txt","compile_receipt.json",t.object_member,t.source_member].sort()));
 q("manifest.schema",m.schema===bm.schema,eq(Object.keys(m).sort(),Object.keys(bm).sort()),m.status==="PREPARED_FOR_ROOT_REVIEW_NO_TRANSPORT",m.distinct_root_review===null,m.no_proof_execution===true);
 q("manifest.identities",eq(m.controller,H(i.controller)),eq(m.workflow,H(i.workflow)));
 for(const k of ["prefix","workflow_path","original_run","original_head","artifact_id","artifact_name","outer_archive","package","package_member","object","object_member","source"])q("manifest."+k,eq(m[k],t[k]));
 q("manifest.receipts",eq(m.original_receipt,t.receipt),eq(m.root_adoption,t.adoption));
 q("limits.literal",eq(m.limits,bm.limits),eq(t.limits,bm.limits),eq(constant(i.controller,"LIMITS"),bm.limits));
 q("limits.requests",m.limits.http_requests===4,m.limits.signed_redirects===1,m.limits.http_seconds===20,m.limits.metadata_bytes===1048576);
 q("limits.resource",m.limits.wall_seconds===180,m.limits.cpu_seconds===60,m.limits.address_space_bytes===536870912,m.limits.tar_bytes===4194304,m.limits.members===16);
 q("limits.rawCapacity",m.limits.chunk_bytes===16384,m.limits.maximum_chunks===64,Math.ceil(t.object.bytes/16384)===expected.chunks,t.raw_chunk_count===expected.chunks,t.raw_chunk_count<=64,t.last_chunk_bytes===expected.last,(t.raw_chunk_count-1)*16384+t.last_chunk_bytes===t.object.bytes,accepted.raw_chunks===t.raw_chunk_count,accepted.last_chunk===t.last_chunk_bytes);
 q("pending.physical",t.physical_readback===null,t.transport_run===null);
 const e=d.spans[0];q("delta.one",d.spans.length===1,i.basis_controller.slice(e.start,e.end)===e.before,eq(d.before,H(i.basis_controller)),eq(d.after,H(i.controller)));
 q("delta.forward",i.basis_controller.slice(0,e.start)+e.after+i.basis_controller.slice(e.end)===i.controller);
 q("delta.inverse",i.controller.slice(0,e.start)+e.before+i.controller.slice(e.start+e.after.length)===i.basis_controller);
 q("delta.meaningfulLines",d.meaningful_line_span_count===(t.part===2?14:15),d.meaningful_line_spans.length===(t.part===2?14:15),eq(d.changed_constants,d.meaningful_line_spans.map(x=>x.name)));
 let rebuilt=i.basis_controller;for(const z of d.meaningful_line_spans.slice().reverse()){if(rebuilt.slice(z.start,z.end)!==z.before)throw Error("line before");rebuilt=rebuilt.slice(0,z.start)+z.after+rebuilt.slice(z.end);}q("delta.allTargetLineForward",rebuilt===i.controller);
 q("delta.constantBoundary",e.before.startsWith("PREFIX = "),e.after.startsWith("PREFIX = "),!/^def |^class /m.test(e.before),!/^def |^class /m.test(e.after),i.controller.slice(i.controller.indexOf("FRAME_PREFIX = "))===i.basis_controller.slice(i.basis_controller.indexOf("FRAME_PREFIX = ")));
 const funcs=s=>{const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(ms.map((x,j)=>[x[1],s.slice(x.index,j+1<ms.length?ms[j+1].index:s.length)]));},now=funcs(i.controller),old=funcs(i.basis_controller);
 q("bodies.names",eq(Object.keys(now),Object.keys(old)),Object.keys(now).length===15);q("bodies.executedPart01",i.controller.slice(i.controller.indexOf("FRAME_PREFIX = "))===i.executed_basis_controller.slice(i.executed_basis_controller.indexOf("FRAME_PREFIX = ")));for(const n of Object.keys(now))q("body.literal."+n,now[n]===old[n]);
 q("archive.bounded",i.controller.includes('decoder.decompress(package, LIMITS["tar_bytes"] + 1)'),i.controller.includes('decoder.unused_data == b"" and decoder.unconsumed_tail == b""'),i.controller.includes('len(members) == 5'),i.controller.includes('stream = archive.extractfile(match[0])'));
 q("transport.readOnly",i.controller.includes('method="GET"'),i.controller.includes('"authorization_on_signed_host"'),i.controller.includes('"second_signed_redirect_forbidden"'),i.controller.includes('"request_retries": 0'));
 q("transport.noExecution",!/^import (?:subprocess|socket)\b/m.test(i.controller),!i.controller.includes("Popen("),!i.controller.includes("exec("),!i.controller.includes("eval("));
 q("workflow.literal",i.workflow===i.basis_workflow.replaceAll(bm.prefix.split("/").at(-1),t.prefix.split("/").at(-1)).replaceAll("StageThirtyThreeLiteralEntry",t.module.split(".").at(-1)));
 q("workflow.gates",i.workflow.includes("timeout-minutes: 6"),i.workflow.includes("contents: read"),i.workflow.includes("actions: read"),i.workflow.includes("cancel-in-progress: false"),i.workflow.includes(t.prefix+"/ACTIVATE.json"),!i.workflow.includes("workflow_dispatch"),!i.workflow.includes("schedule:"));
 const act=JSON.parse(i.activation_template);q("activation.inert",act.static_parent===null,act.manifest===null,act.max_attempts===1,act.read_original_artifact_once===true,eq(act.object,t.object));
 q("decoder.actualRowContract",t.raw_chunk_count===Math.ceil(t.object.bytes/16384),i.decoder.includes("begin.chunk_count!==row.raw_chunk_count"));
 q("decoder.exactCorrected",H(i.decoder).git_blob==="7862a806a61658516d8cde10d6ff8b21dd534922",i.decoder.includes("function rawTransport(log,row,frozen,actual)"),i.decoder.includes("!Array.isArray(receipt.requests)||receipt.requests.length!==4"));
 return{schema:"P196_H10_PREFIX_TRANSPORT_CHECKS_V1",checks:results.length,passed:results.filter(x=>x.passed).length,failures:results.filter(x=>!x.passed),literal_declarations:Object.keys(now),results,
 qualification:"Actual saved PASS/source/object/carrier and immutable code comparisons. Pure JavaScript only; no Python/native, binary/archive, endpoint or ref action."};
})
