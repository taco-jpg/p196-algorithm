function reviewFibreObjectTransportPair(api,H) {
  const checks=[];
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const eq=(a,b)=>stable(a)===stable(b);
  const check=(topic,label,test)=>{checks.push({topic,label,passed:!!test});};
  const map=new Map(api.whole_texts.map(x=>[x.role,x]));
  const txt=k=>{if(!map.has(k))throw Error("Missing role "+k);return map.get(k).text;};
  const js=k=>JSON.parse(txt(k));
  const hash=s=>({...H.fileIdentity(s),git_blob:H.gitBlobSha(s)});
  check("whole_text","exact_seventeen_roles",map.size===17&&api.whole_texts.length===17);
  for(const t of api.whole_texts)check("whole_text",t.role,eq(hash(t.text),t.identity));
  const expectedKeys=["inverse","prefix"];
  check("scope","two_separate_transports",eq(api.targets.map(x=>x.key),expectedKeys));
  check("scope","freeze_only_two_manifest_fields",eq(api.freeze_fields_only,["status","distinct_root_review"]));
  const ad=js("adoption"),meta=js("metadata"),base=txt("baseline_controller"),bm=js("baseline_manifest");
  const run=meta.run.data;
  check("original_custody","terminal_original_run",run.id===53184323837&&run.run_attempt===1&&run.head_sha==="534005cb99baf7d837df84f73d9c6eb4458262dd"&&run.status==="completed"&&run.conclusion==="success");
  check("original_custody","terminal_original_job",meta.jobs.data.jobs.some(j=>j.id===164695002968&&j.head_sha===run.head_sha&&j.status==="completed"&&j.conclusion==="success"));
  check("original_custody","adoption_original_identity",ad.run_id===run.id&&ad.job_id===164695002968&&ad.run_attempt===1&&ad.head===run.head_sha);
  check("original_custody","all_three_original_adopted",ad.status==="ALL_THREE_ORIGINAL_FULL_PASS_ADOPTED"&&ad.results.length===3);
  check("original_custody","zero_accepted_rebuilds",ad.accepted_provider_rebuilds===0&&ad.accepted_provider_replays===0);
  const constantNames=["PREFIX","WORKFLOW","ORIGINAL_RUN","ORIGINAL_HEAD","ARTIFACT_ID","ARTIFACT_NAME","OUTER","PACKAGE","OBJECT","SOURCE","ORIGINAL_RECEIPT","ROOT_ADOPTION","PACKAGE_MEMBER","OBJECT_MEMBER","SOURCE_MEMBER"];
  const begin=base.indexOf("PREFIX = "),end=base.indexOf("MEMBER_NAMES = ");
  const functions=s=>Array.from(s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm),m=>m[1]);
  const baselineFunctions=functions(base);
  const expected=[
    {key:"inverse",source:"e44b8bfe5361720837db4ebccad28e9d7ac8a2da",object:"4ee15aaa952223ab1d865d570ebf4eeebc921cb0",artifact:18419841114,bytes:146928,audits:5,index:2,imports:["Std"]},
    {key:"prefix",source:"aa53a52fc6d4303d5159678e05e26d092df3f56d",object:"4add811cdddfb92eb44cb4ff66b5db58d9024846",artifact:18420225093,bytes:156872,audits:9,index:3,imports:["P196.OriginalCountObserver.SubsetFibreInverse"]}
  ];
  for(let n=0;n<2;n++){
    const t=api.targets[n],e=expected[n],k=t.key,code=txt(k+"_controller"),d=js(k+"_delta"),m=js(k+"_manifest"),a=js(k+"_activation"),r=js(k+"_receipt"),b=r.original_entry.binding;
    const tag=label=>k+"."+label;
    const ck=(topic,label,test)=>check(topic,tag(label),test);
    const entry=ad.results.find(x=>x.source.git_blob===e.source);
    ck("scope","exact_selected_source_object_artifact",t.source.git_blob===e.source&&t.object.git_blob===e.object&&t.object.bytes===e.bytes&&t.compile_carrier.artifact_id===e.artifact);
    ck("delta","exact_one_span",d.spans.length===1);
    const span=d.spans[0],ce=code.indexOf("MEMBER_NAMES = ");
    ck("delta","exact_unique_constant_boundary",begin===419&&span.offset===begin&&span.old===base.slice(begin,end)&&span.new===code.slice(begin,ce)&&base.split(span.old).length===2&&code.split(span.new).length===2);
    ck("delta","forward",base.slice(0,span.offset)+span.new+base.slice(span.offset+span.old.length)===code);
    ck("delta","inverse",code.slice(0,span.offset)+span.old+code.slice(span.offset+span.new.length)===base);
    ck("delta","imports_literal",code.slice(0,begin)===base.slice(0,begin));
    ck("delta","all_runtime_bytes_literal",code.slice(ce)===base.slice(end));
    ck("delta","function_set_literal",eq(functions(code),baselineFunctions));
    for(let i=0;i<baselineFunctions.length;i++){
      const f=baselineFunctions[i],start=base.indexOf("\ndef "+f+"("),stop=i+1<baselineFunctions.length?base.indexOf("\ndef "+baselineFunctions[i+1]+"("):base.indexOf('\nif __name__ == "__main__":');
      const selectedStart=code.indexOf("\ndef "+f+"("),selectedStop=i+1<baselineFunctions.length?code.indexOf("\ndef "+baselineFunctions[i+1]+"("):code.indexOf('\nif __name__ == "__main__":');
      ck("delta","literal_function_"+f,base.slice(start,stop)===code.slice(selectedStart,selectedStop));
    }
    ck("delta","baseline_identity",eq(d.baseline,map.get("baseline_controller").identity));
    ck("delta","selected_identity",eq(d.selected,t.controller)&&eq(hash(code),t.controller));
    const lines=span.new.trimEnd().split("\n"),vars={};
    for(const l of lines){const q=l.match(/^([A-Z_]+) = (.+)$/);if(!q)throw Error("Nonconstant target block");vars[q[1]]=JSON.parse(q[2]);}
    ck("constants","fifteen_exact_bindings",eq(Object.keys(vars),constantNames));
    const wanted={PREFIX:t.prefix,WORKFLOW:t.workflow_path,ORIGINAL_RUN:run.id,ORIGINAL_HEAD:run.head_sha,ARTIFACT_ID:e.artifact,ARTIFACT_NAME:t.compile_carrier.artifact_name,OUTER:t.compile_carrier.outer_archive,PACKAGE:t.compile_carrier.package,OBJECT:t.object,SOURCE:t.source,ORIGINAL_RECEIPT:t.original_receipt,ROOT_ADOPTION:t.original_adoption,PACKAGE_MEMBER:t.compile_carrier.package_member,OBJECT_MEMBER:"object/"+t.module.replaceAll(".","/")+".olean",SOURCE_MEMBER:"source/"+t.module.replaceAll(".","/")+".lean"};
    for(const name of constantNames)ck("constants",name,eq(vars[name],wanted[name]));
    ck("manifest","exact_field_set",eq(Object.keys(m).sort(),Object.keys(bm).sort()));
    ck("manifest","prepared_unfrozen",m.status==="PREPARED_FOR_DISTINCT_ROOT_REVIEW"&&m.distinct_root_review===null);
    for(const name of ["controller","workflow","source","object"])ck("manifest","identity_"+name,eq(m[name],t[name]));
    ck("manifest","original_receipt_adoption",eq(m.original_receipt,t.original_receipt)&&eq(m.root_adoption,t.original_adoption));
    ck("manifest","same_limits",eq(m.limits,bm.limits));
    ck("manifest","exact_original_carrier",m.original_run===run.id&&m.original_head===run.head_sha&&m.artifact_id===e.artifact&&m.artifact_name===t.compile_carrier.artifact_name&&eq(m.outer_archive,t.compile_carrier.outer_archive)&&eq(m.package,t.compile_carrier.package)&&m.package_member===t.compile_carrier.package_member);
    ck("manifest","five_exact_archive_members",eq(m.allowed_members,["compile.stderr.txt","compile.stdout.txt","compile_receipt.json",vars.OBJECT_MEMBER,vars.SOURCE_MEMBER].sort()));
    ck("manifest","paths",m.prefix===t.prefix&&m.workflow_path===t.workflow_path&&m.object_member===vars.OBJECT_MEMBER);
    ck("manifest","no_proof",m.no_proof_execution===true);
    ck("manifest","exact_identity",eq(hash(txt(k+"_manifest")),t.prepared_manifest));
    ck("activation","exact_eight_fields",eq(Object.keys(a).sort(),["schema","repository","branch","static_parent","manifest","max_attempts","read_original_artifact_once","object"].sort()));
    ck("activation","inert_placeholders",a.static_parent==="ROOT_FILL_EXACT_STATIC_COMMIT_AFTER_PUBLICATION"&&a.manifest==="ROOT_FILL_EXACT_FROZEN_MANIFEST_IDENTITY");
    ck("activation","original_once_values",a.schema==="P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_ACTIVATE_V1"&&a.repository==="taco-jpg/p196-algorithm"&&a.branch==="main"&&a.max_attempts===1&&a.read_original_artifact_once===true&&eq(a.object,t.object));
    let wf=txt("baseline_workflow");
    for(const s of d.workflow_exact_substitutions)wf=wf.split(s.old).join(s.new);
    ck("workflow","literal_scoped_substitution",wf===txt(k+"_workflow"));
    ck("workflow","fresh_inert_trigger",wf.includes("      - "+t.prefix+"/ACTIVATE.json\n")&&!wf.includes("workflow_dispatch")&&!wf.includes("schedule:"));
    ck("workflow","read_only_permissions",wf.includes("permissions:\n  contents: read\n  actions: read\n"));
    ck("workflow","pinned_checkout_and_no_credentials",wf.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&wf.includes("persist-credentials: false"));
    ck("workflow","finite_job",wf.includes("timeout-minutes: 6")&&wf.includes("cancel-in-progress: false"));
    ck("receipt","complete_source",eq(hash(r.exact_source_utf8),t.source)&&eq(r.source,t.source)&&eq(r.source_after,t.source));
    ck("receipt","module_imports",r.module===t.module&&eq(r.imports,e.imports));
    ck("receipt","actual_full_pass",r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status);
    ck("receipt","one_actual_source_entry",r.invocations===1&&r.original_entry.source_invocations===0&&r.original_entry.readback_complete===true);
    ck("receipt","no_accepted_rebuilds",r.accepted_provider_compiles===0&&r.accepted_provider_replays===0&&r.provider_source_objects_unchanged===true);
    ck("receipt","same_runtime",eq(r.runtime_integrity_before,r.runtime_integrity_after));
    ck("receipt","same_object",eq(r.object,t.object)&&r.object_versions.length===1&&r.object_versions[0].stage==="compile"&&eq(r.object_versions[0].identity,t.object));
    ck("receipt","original_binding",b.run_id===String(run.id)&&b.run_attempt===1&&b.head===run.head_sha&&b.job_id===164695002968&&b.module===t.module&&eq(b.source,t.source)&&b.max_original_compiler_entries===1);
    ck("receipt","global_original_path_retained",b.global_entry_path==="research/checkpoints/ffba-left-tail-verified52/original_source_entries/"+e.source+".json");
    ck("receipt","expected_audit_count",r.expected_public_theorem_audits===e.audits&&r.expected_imported_axiom_reports===e.audits);
    for(const stage of ["compile","official_checker","imported_axiom_audit"]){
      const v=r.stages[stage];
      ck("receipt",stage+"_success",v.exit_code===0&&v.wall_timeout===false&&v.process_created===true&&v.status==="COLLECTED");
      ck("receipt",stage+"_stdout_hash",eq(hash(v.stdout),v.stdout_identity));
      ck("receipt",stage+"_stderr_hash",eq(hash(v.stderr),v.stderr_identity)&&v.stderr==="");
    }
    ck("receipt","official_checker_subject",r.stages.official_checker.argv.at(-1)===t.module);
    ck("receipt","compile_object_path",r.stages.compile.argv.includes("-o")&&r.stages.compile.argv.some(v=>typeof v==="string"&&v.endsWith("/"+t.module.replaceAll(".","/")+".olean")));
    for(const field of ["inline_axiom_audit","imported_axiom_audit"]){
      const q=r[field];
      ck("receipt",field+"_pass_order",q.passed===true&&q.reports.length===e.audits&&eq(q.expected,b.ordered_audits)&&eq(q.reports.map(x=>x.name),b.ordered_audits)&&q.reports.every(x=>x.axioms.length===0));
    }
    ck("receipt","compile_carrier_exact",eq(r.compile_carrier,t.compile_carrier));
    ck("receipt","compile_carrier_complete_success",r.compile_carrier.transport.exit_code===0&&r.compile_carrier.transport.wall_timeout===false&&r.compile_carrier.immutable_overwrite===false&&r.compile_preserved_before_checker===true);
    ck("adoption","selected_result",!!entry&&entry.module===t.module&&eq(entry.source,t.source)&&eq(entry.object,t.object)&&eq(entry.receipt,t.original_receipt));
    ck("adoption","original_imports_and_audits",eq(entry.imports,r.imports)&&eq(entry.ordered_audits,r.imported_axiom_audit.reports));
    ck("adoption","compile_carrier",eq(entry.compile_carrier,r.compile_carrier));
    ck("adoption","binding_and_commit",eq(entry.original_entry_binding,r.original_entry.binding_identity)&&entry.original_entry_commit===r.original_entry.commit);
    const artifacts=meta.artifacts.data.artifacts.filter(x=>x.id===e.artifact);
    ck("artifact","one_saved_metadata_row",artifacts.length===1);
    const artifact=artifacts[0];
    ck("artifact","exact_original_identity",artifact.name===t.compile_carrier.artifact_name&&artifact.size_in_bytes===t.compile_carrier.outer_archive.bytes&&artifact.digest==="sha256:"+t.compile_carrier.outer_archive.sha256&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha);
    ck("artifact","exact_original_url",artifact.archive_download_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/"+e.artifact+"/zip");
    ck("bounds","smaller_than_successful_donor",t.object.bytes<bm.object.bytes&&t.compile_carrier.outer_archive.bytes<bm.outer_archive.bytes&&t.compile_carrier.package.bytes<bm.package.bytes);
    const chunks=Math.ceil(t.object.bytes/m.limits.chunk_bytes);
    ck("bounds","bounded_exact_output_chunks",chunks===(n===0?9:10)&&chunks<=m.limits.maximum_chunks);
    ck("bounds","unchanged_four_request_route",m.limits.http_requests===4&&m.limits.signed_redirects===1&&m.limits.tar_bytes===4194304&&m.limits.maximum_chunks===64);
  }
  const parent=api.targets[0],child=js("prefix_receipt").original_entry.resolved_project_providers_before_entry;
  check("same_run_parent","exact_one_resolved_parent",child.length===1&&child[0].module===parent.module&&eq(child[0].source,parent.source)&&eq(child[0].object,parent.object)&&eq(child[0].final_local_receipt,parent.original_receipt)&&eq(child[0].compile_carrier,parent.compile_carrier));
  check("same_run_parent","all_original_gates_retained",child[0].kind==="PLANNED_EARLIER_FRESH_TARGET"&&child[0].target_index===2&&child[0].resolution==="SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED");
  return {schema:"ENV_E44_AA53_OBJECT_TRANSPORT_DISTINCT_CHECKS_V1",checks,comparisons:checks.length,failures:checks.filter(x=>!x.passed)};
}