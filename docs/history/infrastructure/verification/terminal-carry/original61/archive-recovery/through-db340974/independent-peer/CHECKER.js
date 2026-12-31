function recovery61PeerChecks(I,H){
 const C=[],add=(id,pass,detail)=>{const a={id,pass:!!pass};if(detail!==undefined)a.detail=detail;C.push(a)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=p=>({git_blob:p?.git_blob,bytes:p?.bytes,sha256:p?.sha256});
 const S=I.script,W=I.workflow,B=I.oldScript,BW=I.oldWorkflow,Inv=I.inverse;
 for(const [kind,before,after,bp,ap] of [["script",B,S,I.oldScriptPin,I.scriptPin],["workflow",BW,W,I.oldWorkflowPin,I.workflowPin]]){
  const v=Inv[kind];add(kind+".before_pin",eq(H(before),pin(bp))&&eq(pin(v.before.pin),pin(bp)));add(kind+".after_pin",eq(H(after),pin(ap))&&eq(pin(v.after.pin),pin(ap)));
  add(kind+".complete_before",v.before.raw===before);add(kind+".complete_after",v.after.raw===after);
  let t=before;
  for(const [i,o]of v.substitutions.entries()){
   const a=Array.isArray(o)?o[0]:o.before,b=Array.isArray(o)?o[1]:o.after,n=t.split(a).length-1;
   if(!Array.isArray(o))add(kind+".replace_count."+i,n===o.count);
   t=t.split(a).join(b);
  }
  add(kind+".whole_forward",t===after);
  for(const[i,o]of [...v.substitutions].reverse().entries()){
   const a=Array.isArray(o)?o[0]:o.before,b=Array.isArray(o)?o[1]:o.after,n=t.split(b).length-1;
   if(!Array.isArray(o))add(kind+".reverse_count."+i,n===o.count);
   t=t.split(b).join(a);
  }
  add(kind+".whole_inverse",t===before);
  add(kind+".same_line_count",before.split("\n").length===after.split("\n").length);
 }
 function blocks(s){const ms=[...s.matchAll(/^(def|class) ([A-Za-z0-9_]+)[^\n]*$/gm)],end=s.indexOf('if __name__ == "__main__":');return ms.map((m,i)=>({kind:m[1],name:m[2],body:s.slice(m.index,i+1<ms.length?ms[i+1].index:end)}))}
 const old=blocks(B),cur=blocks(S);add("blocks.same_names",eq(old.map(x=>[x.kind,x.name]),cur.map(x=>[x.kind,x.name])));
 const changed=new Set(["validate_preparation","validate_activation","verify_native_metadata","original_record_presence","emit_selected","publication_progress","publish_evidence"]);
 let exactFunctions=0,changedFunctions=0,exactClasses=0;
 for(const [i,b] of old.entries()){
 const c=cur[i];if(b.kind==="class"){exactClasses++;add("class.exact."+b.name,b.body===c.body);continue}
 if(changed.has(b.name)){changedFunctions++;let x=b.body;for(const o of Inv.script.substitutions)x=x.split(o.before).join(o.after);add("function.allowed_delta."+b.name,x===c.body)}
 else{exactFunctions++;add("function.exact."+b.name,b.body===c.body)}
 }
 add("blocks.counts",exactFunctions===16&&changedFunctions===7&&exactClasses===3);
 const oldMain=B.slice(B.indexOf('if __name__ == "__main__":')),newMain=S.slice(S.indexOf('if __name__ == "__main__":'));add("entry_guard.exact",oldMain===newMain);
 const required={
 REPO:'"taco-jpg/p196-algorithm"',PLAN_STATUS:'"ROOT_FROZEN_NATIVE61_IMMUTABLE_EVIDENCE_RECOVERY"',BRANCH:'"main"',RECOVERY_BRANCH:'"main"',
 NATIVE_RUN:"52868908296",NATIVE_JOB:"163669065132",NATIVE_HEAD:'"b8f7a2c459c5af1d562e60a01ed7861e8e501750"',
 NATIVE_WORKFLOW_ID:"472486473",NATIVE_WORKFLOW_PATH:'".github/workflows/research-494839-native311-once.yml"',NATIVE_ATTEMPT:"1",
 NATIVE_RUN_CONCLUSION:'"failure"',NATIVE_JOB_CONCLUSION:'"failure"',ARTIFACT_ID:"18290573226",
 ARTIFACT_NAME:'"p196-494839-native311-52868908296-1"',ARTIFACT_BYTES:"36339707",
 ARTIFACT_SHA256:'"ed94054934eacc6ab6ad48570fdc5bac06dc03e757e3e4052bfc0f574f9bffb5"',
 CONTROL_DIR:'"research/checkpoints/494839-native61-immutable-evidence-recovery"',
 SCRIPT_PATH:'CONTROL_DIR + "/recover_original61.py"',ACTIVATION_PATH:'CONTROL_DIR + "/ACTIVATE.json"',
 EXPORT_WORKFLOW:'"P196 494839 Original61 immutable evidence recovery"',
 EXPORT_WORKFLOW_PATH:'".github/workflows/research-494839-native61-immutable-evidence-recovery.yml"',
 CHECKPOINT:'"research/checkpoints/494839-native61-evidence-" + str(NATIVE_RUN)',
 MAX_ENTRIES:"10000",MAX_MEMBER_BYTES:"128 * 1024 * 1024",MAX_TOTAL_BYTES:"1024 * 1024 * 1024",
 MAX_LOG_BYTES:"2750000",MAX_SELECTED_RAW_BYTES:"1000000",MAX_BLOB_POSTS:"1024",MAX_BLOB_BYTES:"64 * 1024 * 1024",
 MAX_PUBLISHED_RAW_BYTES:"256 * 1024 * 1024",BLOB_POST_MIN_INTERVAL_SECONDS:"1.0"};
 for(const[n,v]of Object.entries(required)){const m=S.match(new RegExp("^"+n+" = (.+)$","m"));add("constant."+n,!!m&&m[1]===v);}
 const checks=[
 ["activation_run_number",'"native_run_number": 61'],
 ["metadata_run_number",'run.get("run_number") == 61'],
 ["cohort_bound",'require(0 <= int(parts[1][7:]) < 76,'],
 ["cohort_label",'"Original source directory outside the frozen76-subject cohort"'],
 ["log_reserve","budget = MAX_LOG_BYTES - 256000"],
 ["write_endpoint",'"Only the exact authorized immutable Git blob endpoint is writable"'],
 ["no_redirect_post","BLOB_OPENER = urllib.request.build_opener(RejectPostRedirect())"],
 ["post201","require(response.status == 201"],
 ["response_pin",'result.get("sha") == key and'],
 ["response_url",'result.get("url") == API + endpoint + "/" + key'],
 ["metadata_first",'selected = emit_selected({"kind": "metadata_receipts"}, index)'],
 ["exact_zip",'require(downloaded == {"bytes": ARTIFACT_BYTES, "sha256": ARTIFACT_SHA256},'],
 ["four_reads",'"Only four frozen read-only API endpoints are allowed"'],
 ["one_parent",'== [parent],'],
 ["only_activation",'== [ACTIVATION_PATH], "Only the dedicated recovery selector may change"'],
 ["push_only",'require(os.environ.get("GITHUB_EVENT_NAME") == "push"'],
 ["attempt_one",'require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'],
 ["explicit_authorization",'activation.get("root_authorized_immutable_blobs") is True'],
 ["same_workflow_sha",'os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ.get("GITHUB_SHA")'],
 ["archive_required",'any(row["path"] == "original_artifact.zip" for row in chosen)'],
 ["index_required",'any(row["path"] == "FILE_INDEX.json" for row in chosen)'],
 ["manifest_reserved",'sum(pin["bytes"] for pin in unique.values()) + 4 * 1024 * 1024'],
 ["provider_zip_only",'r"P196__W20ScalarT240__[A-Za-z0-9_]+\\.original\\.json"'],
 ["no_source_inference",'"missing_records_are_not_zero_execution_evidence": True'],
 ["not_assessed",'"source_dispositions": "NOT_ASSESSED"'],
 ["readonly_git",'args[0] in ("rev-parse", "show", "status", "diff-tree")'],
 ["token_stripped",'for key in ("GITHUB_TOKEN", "GH_TOKEN"):'],
 ["no_lazy_fetch",'env["GIT_NO_LAZY_FETCH"] = "1"'],
 ["no_auto_retry",'"automatic_retry": False'],
 ["post_progress",'attempt["state"] = "TRANSPORT_FAILURE_OUTCOME_UNCONFIRMED_NO_RETRY"']
 ];
 for(const[id,literal]of checks)add("boundary."+id,S.includes(literal));
 const main=cur.find(x=>x.name==="main").body;
 add("order.activation_before_metadata",main.indexOf("validate_activation()")<main.indexOf("verify_native_metadata()"));
 add("order.digest_before_extract",main.indexOf("Original artifact ZIP does not match")<main.indexOf("extract_originals(archive)"));
 add("order.metadata_before_posts",main.indexOf("emit_selected(")<main.indexOf("publish_evidence("));
 const post=cur.find(x=>x.name==="post_verified_blob").body;
 add("order.persist_before_post",post.indexOf("publication_progress()")<post.indexOf("BLOB_OPENER.open("));
 add("order.confirm_before_log",post.indexOf('result.get("sha") == key')<post.indexOf('print("P196_IMMUTABLE_BLOB'));
 add("runtime.subprocess_git_only",(S.match(/subprocess\.run\(/g)||[]).length===1&&S.includes('subprocess.run(["git", "--no-replace-objects", *args]'));
 add("runtime.no_shell_or_eval",!/\b(?:eval|exec|os\.system|subprocess\.Popen)\(/.test(S));
 const wfChecks=[
 ["name","name: P196 494839 Original61 immutable evidence recovery"],
 ["push","on:\n  push:\n    branches: [main]"],
 ["trigger","research/checkpoints/494839-native61-immutable-evidence-recovery/ACTIVATE.json"],
 ["permissions","permissions:\n  contents: write\n  actions: read"],
 ["attempt","if: github.run_attempt == 1"],["runner","runs-on: ubuntu-24.04"],
 ["timeout","timeout-minutes: 25"],["checkout","fetch-depth: 2"],["credentials","persist-credentials: false"],
 ["script","run: python3 research/checkpoints/494839-native61-immutable-evidence-recovery/recover_original61.py"],
 ["always_upload","if: always()"],["hidden","include-hidden-files: true"],["retention","retention-days: 30"],
 ["concurrency","cancel-in-progress: false"]
 ];for(const[id,s]of wfChecks)add("workflow."+id,W.includes(s));
 add("workflow.single_python_entry",(W.match(/run: /g)||[]).length===1);
 for(const old of ["52850415918","163606354547","e22c7c7d3a259bc6d4c4abce3c01f8f06769abda","18283570121","30608067","5ac2b652f4a34202085e54b1ff46eaa0a4a9406ebcab0e7e36f8455e510a5433","Original60","original60","NATIVE60","native60"])add("no_old_identity."+old,!S.includes(old)&&!W.includes(old));
 add("acquisition_no_original_reentry",Inv.original_rerun===false&&Inv.original_acquisition.source_reentry===false);
 add("acquisition_log_once_zero",Inv.original_acquisition.log.requests===1&&Inv.original_acquisition.log.bytes_received===0&&Inv.original_acquisition.log.retry===false);
 add("acquisition_unread_archive_once",Inv.original_acquisition.artifact_download.requests===1&&Inv.original_acquisition.artifact_download.contents_read===false);
 add("acquisition_expected_digest",Inv.original_acquisition.artifact_download.expected_bytes===36339707&&Inv.original_acquisition.artifact_download.expected_sha256==="ed94054934eacc6ab6ad48570fdc5bac06dc03e757e3e4052bfc0f574f9bffb5");
 add("source_cohort76",I.selection.subjects.length===76);
 const failures=C.filter(x=>!x.pass);return{schema:"P196_NATIVE61_EVIDENCE_COPY_INDEPENDENT_STATIC_CHECKS_V1",count:C.length,checks:C,failures,failure_count:failures.length,retained:{functions:16,classes:3,modified_functions:7},qualification:"Static control bytes, inverse, generation, call order and configured boundaries only; no reviewed script, download, archive, job log, controller, provider or Lean execution."};
}
