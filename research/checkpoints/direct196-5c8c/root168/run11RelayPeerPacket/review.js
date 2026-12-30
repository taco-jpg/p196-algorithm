function review(R,H) {
  const I=R.author_inputs, A=JSON.parse(I.selected.activation), B=JSON.parse(I.current_base.activation), Q=JSON.parse(I.selected.policy), O=JSON.parse(I.original.policy), X=JSON.parse(I.actual.printed_result), C=JSON.parse(I.commit_api), D=JSON.parse(I.compare_api), rows=[];
  const stable=x=>JSON.stringify(x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))])):Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):x);
  const equal=(x,y)=>stable(x)===stable(y);
  const check=(id,ok,detail)=>rows.push({id,passed:!!ok,detail:detail||null});
  const exact=(id,s,p)=>check(id,equal(H.pin(s),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,p[k]]))),H.pin(s));
  const splitCount=(s,needle)=>s.split(needle).length-1;
  const count=(s,re)=>[...s.matchAll(re)].length;
  const p=A.packet, wf=".github/workflows/p196-terminal-three.yml";
  check("fixed-commit",C.sha==="c7320abd9313531ea4068114825263170d0acb74");
  check("fixed-tree",C.tree.sha==="889739aceac9b24e3d41c139d32bb4d7a486f498");
  check("fixed-parent",equal(C.parents.map(x=>x.sha),["65521c1032c7b0bd1d9aafb038c76923264d5cab"]));
  check("parent-base-event",A.base_commit===C.parents[0].sha&&A.event_before===A.base_commit&&equal(A.parents,[A.base_commit]));
  exact("selected-manifest",I.selected.activation,I.candidate.manifest);
  check("single-detached-pointer",C.message.match(/Terminal-CI-Manifest: ([0-9a-f]{40})/g)?.length===1&&C.message.includes("Terminal-CI-Manifest: "+I.candidate.manifest.git_blob));
  check("maintenance-only-review-gated",A.mode==="maintenance_only"&&A.independent_control_review.status==="PENDING"&&I.selected.source.includes('review.get("status") == "PASS"'));
  check("compare-exact-single-parent",D.base_commit.sha===A.base_commit&&D.merge_base_commit.sha===A.base_commit&&D.ahead_by===1&&D.behind_by===0&&D.total_commits===1);
  const changed=[wf,p+"/ARTIFACT_RELAY_POLICY.json",p+"/artifact_relay.py"].sort();
  check("only-three-paths",equal(D.files.map(x=>x.filename).sort(),changed)&&equal(A.delta.map(x=>x.path).sort(),changed));
  check("same-reviewed-inventory",equal(Object.keys(A.reviewed_files).sort(),Object.keys(B.reviewed_files).sort())&&Object.keys(A.reviewed_files).length===72);
  for(const [path,pin] of Object.entries(A.reviewed_files)){
    if(!changed.includes(path))check("inherited-input:"+path,equal(pin,B.reviewed_files[path]));
  }
  for(const field of ["unchanged_policy_files","reviewed_maintenance_files","reviewed_generated_outputs","unknown_prior_runs_untouched"]){
    check("inherited-map:"+field,equal(A[field],B[field]));
  }
  for(const [path,pin] of Object.entries(A.unchanged_policy_files))check("policy-row:"+path,equal(pin,B.unchanged_policy_files[path]));
  for(const [path,pin] of Object.entries(A.reviewed_maintenance_files))check("maintenance-row:"+path,equal(pin,B.reviewed_maintenance_files[path]));
  for(const row of A.delta){
    check("old-delta:"+row.path,equal(row.old,{mode:B.reviewed_files[row.path].mode,git_blob:B.reviewed_files[row.path].git_blob}));
    check("new-delta:"+row.path,equal(row.new,{mode:A.reviewed_files[row.path].mode,git_blob:A.reviewed_files[row.path].git_blob}));
    check("compare-leaf:"+row.path,D.files.find(x=>x.filename===row.path)?.sha===row.new.git_blob);
  }
  const targetBodies={[wf]:I.selected.workflow,[p+"/artifact_relay.py"]:I.selected.source,[p+"/ARTIFACT_RELAY_POLICY.json"]:I.selected.policy};
  for(const [path,s] of Object.entries(targetBodies))exact("selected-bytes:"+path,s,A.reviewed_files[path]);
  exact("guard-byte-pin",R.guard,A.reviewed_files[p+"/guard.py"]);
  exact("common-byte-pin",R.common,A.reviewed_files[p+"/native_common.py"]);
  exact("base-workflow-byte-pin",I.current_base.workflow,B.reviewed_files[wf]);
  check("seven-tree-responses",I.tree_readbacks.length===7);
  const treeByPath=new Map();
  for(const t of I.tree_readbacks){
    const j=JSON.parse(t.raw);
    check("tree-response:"+t.path,equal(j,t.parsed)&&j.sha===t.sha&&!j.truncated&&Array.isArray(j.tree));
    treeByPath.set(t.path,j);
    if(t.path==="")check("root-tree-binding",j.sha===C.tree.sha);
    else {const i=t.path.lastIndexOf("/"),parent=t.path.slice(0,i<0?0:i),name=t.path.slice(i+1),pr=treeByPath.get(parent);check("tree-parent:"+t.path,!!pr&&pr.tree.some(x=>x.path===name&&x.type==="tree"&&x.mode==="040000"&&x.sha===t.sha));}
  }
  for(const path of changed){
    const i=path.lastIndexOf("/"),pr=treeByPath.get(path.slice(0,i)),name=path.slice(i+1),pin=A.reviewed_files[path];
    check("actual-selected-leaf:"+path,pr?.tree.some(x=>x.path===name&&x.type==="blob"&&x.mode===pin.mode&&x.sha===pin.git_blob&&x.size===pin.bytes));
  }
  let forward=I.original.source;
  check("nine-source-edits",I.source_changes.length===9);
  I.source_changes.forEach(([old,now],i)=>{check("source-unique-old:"+i,splitCount(forward,old)===1);forward=forward.replace(old,now);});
  check("whole-forward-source",forward===I.selected.source);
  let inverse=I.selected.source;
  [...I.source_changes].reverse().forEach(([old,now],i)=>{check("source-unique-new:"+i,splitCount(inverse,now)===1);inverse=inverse.replace(now,old);});
  check("whole-inverse-source",inverse===I.original.source);
  check("source-original-pin",H.pin(I.original.source).git_blob==="84c33a433c548634207780be13365af37f62734d");
  let f=I.original.workflow;
  check("five-workflow-edits",I.workflow_changes.length===5);
  const expectedCounts=[1,1,2,2,2];
  I.workflow_changes.forEach(([old,now],i)=>{check("workflow-old-count:"+i,splitCount(f,old)===expectedCounts[i]);f=f.split(old).join(now);});
  check("whole-forward-workflow",f===I.selected.workflow);
  let inv=I.selected.workflow;
  [...I.workflow_changes].reverse().forEach(([old,now],i)=>{check("workflow-new-count:"+i,splitCount(inv,now)===expectedCounts[expectedCounts.length-1-i]);inv=inv.split(now).join(old);});
  check("whole-inverse-workflow",inv===I.original.workflow);
  check("workflow-original-pin",H.pin(I.original.workflow).git_blob==="8b2483eb2a5c34747628ea5495cb9694e3ae0fe8");
  const bootstrap=[...I.selected.workflow.matchAll(/"(native_common\.py|guard\.py|artifact_relay\.py)":"([0-9a-f]{64})"/g)];
  check("all-six-bootstrap-pins",bootstrap.length===6);
  bootstrap.forEach((m,i)=>check("bootstrap:"+i+":"+m[1],m[2]===A.reviewed_files[p+"/"+m[1]].sha256));
  for(const n of ["native_common.py","guard.py","artifact_relay.py"])check("bootstrap-both-jobs:"+n,bootstrap.filter(m=>m[1]===n).length===2);
  check("both-depth-two",count(I.selected.workflow,/fetch-depth: 2/g)===2&&!/fetch-depth: [^2]/.test(I.selected.workflow));
  check("guard-sole-parent-and-mode",R.guard.includes('activation["parents"] == parents and len(parents) == 1')&&R.guard.includes('activation["mode"] in ("maintenance_only", "native")'));
  check("guard-exact-event",R.guard.includes('event["after"] == sha and event["before"] == activation["event_before"]')&&R.guard.includes('not event.get("deleted") and not event.get("forced")'));
  check("guard-parent-custody",R.guard.includes('for ref in (activation["base_commit"], *parents):')&&A.base_commit===A.parents[0]);
  check("guard-checks-all-raw-inputs",R.guard.includes('for path, pin in sorted(files.items()):')&&R.guard.includes('read_exact_tree_file(root, path, pin)')&&R.guard.includes('sorted(actual_names) == sorted(expected_names)'));
  check("workflow-read-only",I.selected.workflow.includes("permissions:\n  contents: read\n  actions: read")&&!/\b(?:contents|actions): write/.test(I.selected.workflow));
  check("workflow-no-rerun-trigger",I.selected.workflow.includes("on:\n  push:")&&!/workflow_dispatch|workflow_run:|pull_request:/.test(I.selected.workflow));
  check("workflow-exact-ref",I.selected.workflow.includes("research/direct196-terminal-three-5c8c")&&Q.temporary_ref===A.ref);
  check("workflow-credentials-not-persisted",count(I.selected.workflow,/persist-credentials: false/g)===2);
  check("workflow-only-two-relay-actions",count(I.selected.workflow,/artifact_relay\.py" (prepare|emit)/g)===2&&!/run_native\.py|maintenance\.py|git_publish_maintenance|stage_original_blob/.test(I.selected.workflow));
  check("workflow-pinned-actions",[...I.selected.workflow.matchAll(/uses: ([^\n]+)/g)].every(m=>/@[0-9a-f]{40}$/.test(m[1])));
  check("no-cancellation-or-open-matrix",I.selected.workflow.includes("cancel-in-progress: false")&&I.selected.workflow.includes("max-parallel: 4")&&I.selected.workflow.includes("needs.capture.result == 'success'"));
  check("same-run-derived-artifact",I.selected.workflow.includes("artifact-ids: ${{ needs.capture.outputs.artifact_id }}")&&!I.selected.workflow.includes("run-id:")&&I.selected.workflow.includes("TERMINAL_RELAY_MANIFEST_SHA256: ${{ needs.capture.outputs.manifest_sha256 }}"));
  check("two-failure-uploads",count(I.selected.workflow,/if: always\(\)/g)===2&&I.selected.workflow.includes("if-no-files-found: error"));
  check("unchanged-resource-policy",equal(Q.limits,O.limits)&&equal(Q.restrictions,O.restrictions));
  check("exact-relay-resources",Q.limits.memory_bytes===8589934592&&Q.limits.cpu_count===1&&Q.limits.cpu_seconds===600&&Q.limits.wall_seconds===900);
  check("bounded-carriers",Q.limits.shard_count===64&&Q.limits.raw_chunk_bytes===2097152&&Q.limits.shard_json_bytes===4194304&&Q.limits.per_job_log_bytes===8388608);
  check("exact-source-constants",I.selected.source.includes('SOURCE_RUN = 52826040458')&&I.selected.source.includes('SOURCE_ARTIFACT = 18271648914')&&I.selected.source.includes('SOURCE_ZIP_BYTES = 59531396'));
  const run=JSON.parse(I.actual.run),jobs=JSON.parse(I.actual.jobs),arts=JSON.parse(I.actual.artifacts);
  check("original-run-metadata",run.id===52826040458&&run.head_sha===A.base_commit&&run.workflow_id===Q.original.workflow_id&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure");
  check("original-maintenance-failed-native-skipped",jobs.jobs.some(j=>j.name==="maintenance"&&j.conclusion==="failure")&&jobs.jobs.some(j=>j.name==="native"&&j.conclusion==="skipped"&&j.steps.length===0));
  const art=arts.artifacts.find(x=>x.id===18271648914);
  check("exact-original-artifact",arts.total_count===1&&art.name===Q.original.artifact_name&&art.size_in_bytes===Q.original.artifact_bytes&&art.digest==="sha256:"+Q.original.artifact_sha256&&!art.expired&&art.workflow_run.id===run.id&&art.workflow_run.head_sha===run.head_sha);
  exact("original-full-job-log-pin",I.actual.full_job_log,Q.original.original_job_log);
  exact("printed-result-pin",I.actual.printed_result,Q.original.result_pin);
  check("original-result-failure",X.status==="FAILED_MAINTENANCE"&&X.failure==="Required maintenance command failed: checkpoints-write"&&X.run_id===String(run.id)&&X.commit===run.head_sha&&X.native_actions===0&&X.ref_mutations===0&&!X.all_required_checks_passed);
  const stripped=I.actual.full_job_log.split("\n").map(l=>l.replace(/^\d{4}-\d\d-\d\dT\S+Z /,""));
  const ri=stripped.findIndex(l=>l.startsWith("TERMINAL_MAINTENANCE_RESULT "));let block=[];
  if(ri>=0){block.push(stripped[ri].slice("TERMINAL_MAINTENANCE_RESULT ".length));for(let j=ri+1;j<stripped.length;j++){block.push(stripped[j]);if(stripped[j]==="}")break;}}
  check("exact-result-from-actual-log",block.join("\n")+"\n"===I.actual.printed_result);
  check("actual-upload-count",I.actual.full_job_log.includes("there will be 45 files uploaded")&&Q.original.observed_uploaded_files===45);
  check("actual-upload-digest-size",I.actual.full_job_log.includes(Q.original.artifact_sha256)&&I.actual.full_job_log.includes("Final size is 59531396 bytes. Artifact ID is 18271648914"));
  check("complete-member-counts",Q.member_count===39&&Q.selected_members.length===39&&X.commands.length===32&&X.generated_changes.length===6);
  const expected={"RESULT.json":{...Q.original.result_pin,role:"original_controller_result"}};
  for(const c of X.commands){expected[c.log.path]={...c.log,role:"original_command_log",command:c.name};}
  for(const g of X.generated_changes){expected["generated/"+g.path]={...g,role:"actual_generated_file",target_path:g.path};}
  check("selected-exact-path-set",equal(Object.keys(expected).sort(),Q.selected_members.map(x=>x.path).sort())&&new Set(Q.selected_members.map(x=>x.path)).size===39);
  for(const s of Q.selected_members){const e=expected[s.path];check("original-member-pin:"+s.path,!!e&&["bytes","sha256","git_blob"].every(k=>s[k]===e[k]));check("original-member-role:"+s.path,!!e&&s.role===e.role&&(!s.path.startsWith("generated/")||(s.mode==="100644"&&s.target_path===e.target_path&&!e.deleted)));}
  check("generated-byte-total",X.generated_changes.reduce((n,x)=>n+x.bytes,0)===58696569&&Q.generated_bytes===58696569);
  const diagnostic=Q.selected_members.filter(x=>!x.path.startsWith("generated/")).sort((a,b)=>a.path<b.path?-1:1);
  const generated=Q.selected_members.filter(x=>x.path.startsWith("generated/")).sort((a,b)=>a.path<b.path?-1:1);
  check("diagnostic-first-complete-order",diagnostic.length===33&&generated.length===6&&diagnostic[0].path==="RESULT.json"&&I.selected.source.includes('sorted(expected, key=lambda name: (name.startswith("generated/"), name))'));
  check("whole-archive-before-member",I.selected.source.indexOf('zip_pin = download_original')<I.selected.source.indexOf('with zipfile.ZipFile')&&I.selected.source.includes('total == SOURCE_ZIP_BYTES and digest.hexdigest() == SOURCE_ZIP_SHA'));
  check("result-verified-before-encoding",I.selected.source.indexOf('equal_pin(result_raw, original["result_pin"])')<I.selected.source.indexOf('for name in sorted(expected, key='));
  check("no-extractall",!/\bextract(?:all)?\s*\(/.test(I.selected.source)&&I.selected.source.includes('archive.open(name, "r")'));
  check("safe-inventory-and-caps",["safe_member(checked)","name.casefold() not in folded","not stat.S_ISLNK(mode)","not info.flag_bits & 1","stat.S_IFREG","limits[\"zip_total_bytes\"]","limits[\"zip_member_bytes\"]"].every(s=>I.selected.source.includes(s)));
  check("single-original-download-call",count(I.selected.source,/download_original\(/g)===2&&I.selected.source.includes('path.open("xb")'));
  check("read-only-actions-api",I.selected.source.includes('path.startswith("/repos/" + REPOSITORY + "/actions/")')&&!/\bmethod\s*=\s*["'](?:POST|PATCH|PUT|DELETE)/.test(I.selected.source)&&!/\bsubprocess\b|\bos\.system\b|\bexec\(/.test(I.selected.source));
  check("redirect-token-stripping",I.selected.source.includes('next_request.remove_header("Authorization")')&&I.selected.source.includes('next_request.remove_header("Proxy-Authorization")')&&I.selected.source.includes('parsed.scheme == "https"'));
  check("credential-safe-failure",I.selected.source.includes('else "Relay operation failed; no URL, credential or unverified bytes are printed."')&&I.selected.source.includes('HTTPStatus(status).phrase'));
  check("same-run-bundle-binding",['manifest["relay_run_id"] == os.environ["GITHUB_RUN_ID"]','manifest["relay_run_attempt"] == "1"','manifest["relay_commit"] == os.environ["GITHUB_SHA"]','manifest["activation"] == binding["manifest"]','manifest_pin["sha256"] == expected_sha'].every(s=>I.selected.source.includes(s)));
  check("chunk-reconstruction-identities",['"original_member": pin','"raw_chunk": identity(part)','"gzip_chunk": identity(compressed)','"offset": offset','gzip.compress(part, compresslevel=6, mtime=0)','equal_pin(raw, selected)'].every(s=>I.selected.source.includes(s)));
  check("bounded-framed-emission",['TERMINAL_ORIGINAL_RELAY_MANIFEST ','TERMINAL_ORIGINAL_RELAY_BEGIN ','TERMINAL_ORIGINAL_RELAY_CHUNK ','TERMINAL_ORIGINAL_RELAY_END ','limits["per_job_log_bytes"] - 65536'].every(s=>I.selected.source.includes(s)));
  check("failed-action-preservation",I.selected.source.includes('require(not result_path.exists(), "Existing relay result must be preserved")')&&I.selected.source.includes('"status": "FAILED_RELAY_PRESERVED"')&&I.selected.source.includes('atomic_json(result_path, result)'));
  check("no-new-execution-claim",I.qualifications.python_execution===false&&I.qualifications.artifact_acquisition===false&&I.qualifications.archive_extraction===false&&I.qualifications.native_actions===0&&I.qualifications.ref_mutations===0&&I.qualifications.full_checkpoint_diagnostic==="DECLARED_IN_ORIGINAL_RESULT_NOT_YET_ACQUIRED");
  const author=JSON.parse(R.author_result),oldAuthor=JSON.parse(R.author_original_result),corr=JSON.parse(R.author_checker_correction);
  check("original-author-failure-retained",oldAuthor.failed===1&&oldAuthor.passed===271);
  check("selected-author-checks-retained",author.failed===0&&author.passed===272);
  check("author-only-correction",JSON.stringify(corr).includes("checker")&&JSON.stringify(corr).includes("job"));
  return {schema:"p196.run11.relay.distinct-review.checks.v1",status:rows.every(x=>x.passed)?"PASS_SOURCE_METADATA_ONLY":"FAIL_REVIEW_CHECKS",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,checks:rows,execution:{javascript_checks:true,python:false,artifact_acquisition:false,archive_extraction:false,native_actions:0,provider_actions:0,ref_mutations:0}};
}
return review;
