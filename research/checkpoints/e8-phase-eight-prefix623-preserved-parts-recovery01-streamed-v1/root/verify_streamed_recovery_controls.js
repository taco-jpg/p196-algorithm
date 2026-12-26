function verifyPrefix623StreamRecoveryControls(){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),key="Prefix623StreamRecovery",p=load(key+"Packet"),iv=load(key+"Inverse"),fi=load(key+"FunctionIdentity"),checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ck(name,ok){checks.push({name,ok:!!ok});if(!ok)throw Error(name);}
 function pin(name,t,want){ck(name,eq(G.textPin(t),{git_blob:want.git_blob,sha256:want.sha256,bytes:want.bytes}));}
 const src=load(key+"SourceText"),wf=load(key+"WorkflowText"),base=load(key+"BaselineSourceText"),bwf=load(key+"BaselineWorkflowText");
 for(const [label,a,b,v]of[["source",base,src,iv.source],["workflow",bwf,wf,iv.workflow]]){
  pin(label+" actual baseline",a,v.baseline);pin(label+" actual successor",b,v.successor);
  const edits=label==="source"?v.groups:v.groups.flatMap(g=>g.edits.map(e=>({...e,label:g.label})));
  let x=a;for(const e of edits){ck(label+" exact before "+e.label+" "+e.offset_utf16,x.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);x=x.slice(0,e.offset_utf16)+e.after+x.slice(e.offset_utf16+e.before.length);}
  ck(label+" full forward",x===b);
  for(const e of [...edits].reverse()){ck(label+" exact inverse "+e.label+" "+e.offset_utf16,x.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);x=x.slice(0,e.offset_utf16)+e.before+x.slice(e.offset_utf16+e.after.length);}
  ck(label+" full inverse",x===a);
 }
 ck("Exact23 source and10 workflow groups",iv.source.groups.length===23&&iv.workflow.groups.length===10);
 ck("Workflow literal region counts",iv.workflow.groups.every(g=>g.occurrences===g.edits.length)&&iv.workflow.groups.reduce((n,g)=>n+g.edits.length,0)===20);
 for(const f of fi.unchanged_declarations){pin("Unchanged declaration pin "+f.name,f.text,f.pin);ck("Actual old declaration "+f.name,base.includes(f.text));ck("Actual new declaration "+f.name,src.includes(f.text));}
 ck("Nine generic declarations unchanged",fi.unchanged_declarations.length===9);
 const contracts=[
 'assert path in ("/git/blobs", "/git/trees")','assert method == "GET" and body is None','assert path[len("/git/blobs/"):] in ALLOWED_PART_BLOBS','assert STATE["git_tree_reads"] <= 16',
 'assert part_count == len(ALLOWED_PART_BLOBS) == 62','assert chain == PRESERVED_CURRENT_TREE and rooted_count == 217','assert prior["status"] == "FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"',
 'with target.open("xb") as output:','assert output.write(piece) == len(piece)','running_sha.update(piece)','assert offset == target.stat().st_size == size and running_sha.hexdigest() == digest','with zipfile.ZipFile(archive_path) as z:',
 'if path in ROOTED_FILES:\n                assert row == ROOTED_FILES[path]','if origin.get("opaque_original_journal") or origin.get("opaque_original_metadata"):\n                text = None',
 'assert len(STATE["files"]) == 305','assert len(STATE["retained_part_reads"]) == 62','assert len(STATE["rooted_files_reused"]) == 217','assert len(STATE["large_original_members"]) == 3',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"',
 '"metadata_json_parsed": False','"inner_archive_expanded": False','"original623_semantic_acceptance_claimed": False',
 'assert offset == info.file_size and (crc32 & 0xffffffff) == info.CRC',
 'if expected["sha256"] is not None:\n                assert digest.hexdigest() == expected["sha256"]'
 ];
 contracts.forEach((s,i)=>ck("Reviewed runtime contract "+i,src.includes(s)));
 ck("No original artifact or log endpoints",!src.includes("/actions/artifacts/")&&!src.includes("/logs")&&!src.includes("/actions/jobs/"));
 ck("No original run request",!src.includes('request("/actions/runs/" + str(ORIGINAL_RUN)'));
 ck("No whole archive memory buffer",!src.includes("io.BytesIO(")&&!src.includes("data.extend(piece)"));
 ck("No executable compiler or intake subprocess",!/\b(?:subprocess|os\.system|os\.exec|exec\(|eval\()/.test(src));
 const plan=load(key+"Plan"),prior=load("Prefix623Collector01Receipt"),parts=load(key+"CombinedParts");
 ck("Actual original receipt loaded",!!prior&&prior.current_tree===p.preserved_partial_tree&&prior.files.length===220);
 pin("Exact already acquired original receipt",load("Prefix623Collector01ReceiptText"),p.original_custody.receipt);
 ck("Original failed upload remains untrusted",prior.uploads.at(-1).status==="STARTED"&&plan.failure.whole_blob_creation_confirmed===false);
 ck("Exact two preserved archive manifests",parts.archives.length===2&&parts.preserved_current_tree===prior.current_tree);
 for(const a of parts.archives){const want=plan.original_archive_bindings.find(x=>x.artifact_id===a.artifact_id);ck("Archive original identity "+a.artifact_id,!!want&&want.bytes===a.archive_bytes&&want.sha256===a.archive_sha256&&want.retained_part_count===a.parts.length);let off=0;for(const part of a.parts){const row=prior.files.slice(0,217).find(x=>x.path===part.path);ck("Exact rooted original part "+part.path,!!row&&part.offset===off&&part.bytes===Math.min(4194304,a.archive_bytes-off)&&part.git_blob_sha===row.git_blob_sha&&part.sha256===row.sha256&&part.bytes===row.bytes);off+=part.bytes;}ck("Archive full byte count "+a.artifact_id,off===a.archive_bytes);}
 ck("Exact original metadata facts reused",eq(plan.original_producer,{head:prior.original_head,run:prior.original_run,job:prior.original_job,attempt:1,terminal:"SUCCESS"}));
 ck("Fixed scoped counts",plan.scope.predicted_complete_output_files===305&&plan.scope.predicted_new_output_paths===88&&plan.scope.original_zip_members===159);
 ck("Unchanged limits",eq(plan.limits,{cpu_affinity:1,address_space_bytes:1073741824,cpu_seconds:600,internal_wall_seconds:1200,outer_timeout_seconds:1260,kill_after_seconds:30,publish_step_minutes:22,job_minutes:30,api_timeout_seconds:45,api_response_bytes:8388608,unchanged:true}));
 ck("Future outputs remain null",Object.values(p.future_outputs).every(v=>v===null));
 const m=load(key+"CandidateMetadata");ck("Candidate sole immutable draft parent",m.parents.length===1&&m.parents[0].sha===p.parent&&m.tree.sha===load(key+"CandidateTree"));
 ck("Workflow resource caps",wf.includes("timeout-minutes: 30")&&wf.includes("timeout --signal=TERM --kill-after=30s 1260s python3")&&wf.includes("timeout-minutes: 22"));
 return {schema:"e8-root-prefix623-streamed-recovery-controls-v1",status:"PASS_SOURCE_CONTROLS_ONLY_PENDING_FULL_CUSTODY_AND_OVERLAY",candidate:m.sha,source:p.source,workflow:p.workflow_source,source_inverse_groups:23,workflow_inverse_groups:10,unchanged_declarations:9,preserved_raw_parts:62,checks,original_api_calls:0,proof_calls:0,intake_calls:0,new_acceptance:0};
}
