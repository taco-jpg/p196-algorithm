function reviewProfile16Inspector(input,pin){
  const checks=[];const check=(name,value,detail)=>{const passed=Boolean(value);checks.push({name,passed,...(detail===undefined?{}:{detail})});if(!passed)throw Error("Independent control review failed: "+name);};
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));return x;}
  const {cfg,records,delta,compare,manifest,receipt,failure,request,contract,bindings}=input;
  function bindingMatches(actual,expected){return actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&actual.git_blob===(expected.git_blob??expected.git_blob_sha1);}
  for(const r of records){check("Full text identity "+r.key,bindingMatches(pin(r.content),r)&&r.api_git_blob===r.git_blob);}
  const rec=Object.fromEntries(records.map(r=>[r.key,r]));
  const before=rec["baseline_inspect_failure.py"].content,after=rec["current_inspect_failure.py"].content;
  const wb=rec["baseline_research-serotine95-classifier-failure-inspection.yml.txt"].content,wa=rec["current_research-serotine95-classifier-failure-inspection.yml.txt"].content;
  check("Delta authentic baseline and actual source snapshot",delta.baseline_commit===cfg.baseline&&delta.source_snapshot===cfg.snapshot);
  check("Exactly eight controller and two workflow patches",delta.controller.patches.length===8&&delta.workflow.patches.length===2);
  for(const [label,left,right,part] of [["controller",before,after,delta.controller],["workflow",wb,wa,delta.workflow]]){
    check(label+" old complete binding",bindingMatches(pin(left),part.old));
    check(label+" current complete binding",bindingMatches(pin(right),part.new));
    let f=left;
    for(let i=0;i<part.patches.length;i++){const p=part.patches[i];check(label+" sequential forward preimage "+i,f.slice(p.offset,p.offset+p.old.length)===p.old);f=f.slice(0,p.offset)+p.new+f.slice(p.offset+p.old.length);}
    check(label+" whole forward bytes",f===right);
    let r=right;
    for(let i=part.patches.length-1;i>=0;i--){const p=part.patches[i];check(label+" sequential reverse preimage "+i,r.slice(p.offset,p.offset+p.new.length)===p.new);r=r.slice(0,p.offset)+p.old+r.slice(p.offset+p.new.length);}
    check(label+" whole inverse bytes",r===left);
  }
  const finalIf=source=>source.indexOf('\nif __name__ == "__main__":');
  function top(source){const mm=[...source.matchAll(/^(class|def) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return mm.map((m,i)=>({kind:m[1],name:m[2],body:source.slice(m.index,i+1<mm.length?mm[i+1].index:finalIf(source))}));}
  const oldTop=top(before),newTop=top(after),functions=[];
  check("Complete nineteen top-level declarations retained",oldTop.length===19&&newTop.length===19&&eq(oldTop.map(x=>[x.kind,x.name]),newTop.map(x=>[x.kind,x.name])));
  check("Eighteen callable definitions retained including redirect method",[...before.matchAll(/^[ \t]*def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].length===18&&[...after.matchAll(/^[ \t]*def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].length===18);
  for(let i=0;i<oldTop.length;i++){
    const a=oldTop[i],b=newTop[i];let expected=a.body;
    if(a.name==="preflight"){
      expected=expected.replace('request["prior_connector_failure_artifact_acquisitions"] == 1','request["prior_connector_failure_artifact_acquisitions"] == 0').replace('review["prior_connector_failure_artifact_acquisitions"] == 1','review["prior_connector_failure_artifact_acquisitions"] == 0');
    }
    if(a.name==="main"){
      expected=expected.replace('"prior_connector_failure_artifact_acquisitions": 1,','"prior_connector_failure_artifact_acquisitions": 0,').replace('"prior_connector_materialization_file_id": "file_00000000002492a7b943cbed3c7c8dcd",','"prior_connector_materialization_file_id": None,');
    }
    check("Complete declaration exact permitted delta: "+a.name,expected===b.body);
    functions.push({name:a.name,kind:a.kind,old:pin(a.body),new:pin(b.body),changed:a.body!==b.body});
  }
  check("Only preflight and main declaration bodies change",eq(functions.filter(x=>x.changed).map(x=>x.name),["preflight","main"]));
  check("Entrypoint invocation unchanged",before.slice(finalIf(before))===after.slice(finalIf(after)));
  for(const n of ["REPO","BRANCH","PACKET","WORKFLOW","TEMPLATE","MAX_API","MAX_MEMBER","MAX_TOTAL","BUDGET"]){
    const re=new RegExp("^"+n+" = .*$","m");check("Unchanged configuration "+n,before.match(re)?.[0]===after.match(re)?.[0]);
  }
  for(const [file,count] of [["REQUEST.json",27],["ORIGINAL_INPUT_BINDINGS.json",38],["CONTROL_REVIEW_CONTRACT.json",14]]){
    const part=delta.metadata[file],oldRec=rec["baseline_"+file],newRec=rec["current_"+file];
    check(file+" metadata count and complete old/new identities",part.patches.length===count&&bindingMatches(pin(oldRec.content),part.old)&&bindingMatches(pin(newRec.content),part.new));
    function apply(obj,list,reverse){const x=JSON.parse(JSON.stringify(obj));for(const p of list){const keys=p.path.slice(1).split("/").map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));let at=x;for(const k of keys.slice(0,-1)){if(!at||typeof at!=="object")throw Error("Invalid metadata parent "+p.path);at=at[k];}const k=keys.at(-1),oldPresent=reverse?p.new_present:p.old_present,newPresent=reverse?p.old_present:p.new_present,old=reverse?p.new:p.old,next=reverse?p.old:p.new;const has=Object.prototype.hasOwnProperty.call(at,k);if(has!==oldPresent||(has&&!eq(at[k],old)))throw Error("Metadata preimage "+file+" "+p.path);if(newPresent)at[k]=next;else delete at[k];}return x;}
    const old=JSON.parse(oldRec.content),now=JSON.parse(newRec.content);
    check(file+" all field preimages and complete forward structure",eq(apply(old,part.patches,false),now));
    check(file+" all field preimages and complete inverse structure",eq(apply(now,[...part.patches].reverse(),true),old));
  }
  const failureLiteral=JSON.parse(after.match(/^FAILURE_ARTIFACT = (\{[\s\S]*?^\})/m)[1]);
  const originalLiteral=JSON.parse(after.match(/^ORIGINAL_IDENTITY = (\{[\s\S]*?^\})/m)[1]);
  const carrierLiteral=JSON.parse(after.match(/^CARRIER_PREFIX = (.*)$/m)[1]);
  check("Exact current failure identity repeated consistently",eq(failureLiteral,request.failure_artifact)&&eq(failureLiteral,contract.failure_artifact)&&eq(failureLiteral,bindings.failure_artifact_expected)&&eq(failureLiteral,manifest.failure_artifact));
  check("Exact original native identity is comparison-only",eq(originalLiteral,request.original_identity_for_metadata_comparison_only)&&eq(originalLiteral,bindings.failed_frozen_request_body.original)&&eq(originalLiteral,failure.source_controls.request.original)&&eq(originalLiteral,input.cachedOriginal));
  check("Exact expected carrier prefix",carrierLiteral===failure.source_controls.request.carrier_prefix);
  check("Inactive request and honest null approval",request.status==="UNFROZEN"&&request.activation_base===null&&request.root_control_review===null&&request.source_snapshot===cfg.snapshot);
  check("No prior wrapper acquisition, no connector materialization",request.prior_connector_failure_artifact_acquisitions===0&&request.prior_connector_file_id===null&&request.prior_connector_materialization_unpacked===false);
  check("One future wrapper, zero original/proof/Git operations",request.planned_failure_artifact_acquisitions===1&&["original_artifact_requests","native_proof_commands","git_mutations"].every(k=>request[k]===0));
  check("No inherited classifier file identifier",!after.includes("file_00000000002492a7b943cbed3c7c8dcd"));
  check("Request exact executable bindings",bindingMatches(pin(after),request.controller)&&bindingMatches(pin(wa),request.workflow_template));
  check("Actual source snapshot controller copy exact",after===rec["snapshot_inspect_failure.py"].content);
  check("Actual source snapshot workflow copy exact",wa===rec["snapshot_research-serotine95-classifier-failure-inspection.yml.txt"].content);
  check("Contract unchanged schema/status and new exact reviewed snapshot",contract.required_review_schema==="p196-r95-classifier-failure-inspection-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_INSPECTION_PENDING"&&contract.reviewed_commit===cfg.snapshot);
  check("Contract still needs genuine root freeze",contract.actual_review_received===false&&contract.root_control_review===null&&contract.activation_base===null&&contract.blockers.length===0);
  check("Current contract exact executable pins",bindingMatches(pin(after),contract.controller)&&bindingMatches(pin(wa),contract.workflow_template));
  const guardTests=[
    ["Frozen request mandatory",'need(request["status"] == "FROZEN", "REQUEST_NOT_FROZEN")'],
    ["Fixed CI push branch attempt",'os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'],
    ["Exact sole-parent activation",'lineage == [head, request["activation_base"]]'],
    ["Exact two changed activation paths",'sorted(changed) == sorted([PACKET + "/REQUEST.json", WORKFLOW])'],
    ["Original source ancestry",'git("merge-base", "--is-ancestor", request["source_snapshot"], "HEAD")'],
    ["Root review ancestry",'git("merge-base", "--is-ancestor", review_pin["commit"], "HEAD")'],
    ["Root review full copy identity",'need((HERE / "ROOT_CONTROL_REVIEW.json").read_bytes() == review_data, "ROOT_REVIEW_COPY")'],
    ["Root review exact failure artifact",'need(review["failure_artifact"] == FAILURE_ARTIFACT, "ROOT_REVIEW_ARTIFACT")'],
    ["Root review genuine scope",'review["reviewed_commit"] == request["source_snapshot"] and review["blockers"] == []'],
    ["Fixed root report path",'review_path == PACKET + "/ROOT_CONTROL_REVIEW.json"'],
    ["Zero-write Git verb allowlist",'args[0] in ("rev-parse", "rev-list", "show", "diff", "merge-base")'],
    ["Read-only Git sanitized global config",'"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_SYSTEM": os.devnull'],
    ["Unchanged Git bounded pack settings",'"-c", "core.packedGitWindowSize=8m", "-c", "core.packedGitLimit=32m"'],
    ["Unchanged Git delta-cache setting",'"-c", "core.deltaBaseCacheLimit=8m"'],
    ["Download counter before single wrapper endpoint",'state["new_failure_artifact_acquisitions"] = 1'],
    ["Fixed failure artifact endpoint",'path = API + "/actions/artifacts/" + str(FAILURE_ARTIFACT["id"])'],
    ["Metadata exact id and size",'metadata["id"] == FAILURE_ARTIFACT["id"] and metadata["size_in_bytes"] == FAILURE_ARTIFACT["bytes"]'],
    ["Metadata exact digest and expiration",'metadata["digest"] == "sha256:" + FAILURE_ARTIFACT["sha256"] and metadata["expired"] is False'],
    ["Metadata exact failed transport run and head",'metadata["workflow_run"]["id"] == FAILURE_ARTIFACT["run_id"]'],
    ["Storage credentials forbidden",'need(not request.has_header("Authorization"), "STORAGE_AUTHORIZATION_FORBIDDEN")'],
    ["Signed storage HTTPS and absent userinfo",'parsed.scheme == "https" and parsed.username is None and parsed.password is None'],
    ["Storage redirects remain bounded",'for redirect in range(4):'],
    ["Whole wrapper size and digest",'len(raw) == FAILURE_ARTIFACT["bytes"] and sha(raw) == FAILURE_ARTIFACT["sha256"]'],
    ["Exactly three failure ZIP members",'need(len(infos) == 3, "FAILURE_MEMBER_COUNT")'],
    ["Safe flat member paths",'need(str(relative(name)) == name and "/" not in name, "FAILURE_MEMBER_PATH")'],
    ["No duplicate/directory members",'name not in members and not item.is_dir()'],
    ["Only regular file ZIP members",'stat.S_IFMT(mode) in (0, stat.S_IFREG)'],
    ["ZIP encryption and method guard",'not item.flag_bits & 1 and item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)'],
    ["Per-member expanded cap",'0 <= item.file_size <= MAX_MEMBER'],
    ["Total expanded cap",'need(total <= MAX_TOTAL, "FAILURE_EXPANDED_SIZE")'],
    ["Exact two JSON and one log roles",'sum(name.endswith(".log") for name in members) == 1'],
    ["Authentic failure error and status",'receipt["status"] == "ARCHIVAL_FAILED" and receipt["error"] == "RemoteDisconnected"'],
    ["Original metadata same in both receipt files",'receipt["original"] == partial["original"] == ORIGINAL_IDENTITY'],
    ["Actual carrier remains null",'receipt["carrier_prefix"] == CARRIER_PREFIX and receipt["carrier_commit"] is None'],
    ["No invented proof credit",'receipt["proof_native_commands"] == 0 and receipt["mathematical_acceptance"] is None'],
    ["Observed phase and request counter",'receipt["stage"] in STAGES and receipt["artifact_download_attempts"] in (0, 1)'],
    ["Recorded original ZIP requires actual request",'receipt["artifact_download_attempts"] == 1, "VERIFIED_ZIP_WITHOUT_RECORDED_REQUEST"'],
    ["Partial inventory remains bounded",'isinstance(partial["created"], dict) and len(partial["created"]) <= 280'],
    ["No asserted independent existing-blob verification",'"partial_blob_existence_independently_checked": False'],
    ["No asserted original body acquisition",'"original_native_artifact_acquired_by_this_reader": False'],
    ["No asserted original body digest review",'"original_native_artifact_body_rehashed_by_this_reader": False'],
    ["No automatic original-artifact recovery",'No original proof artifact request is authorized by this inspection.']
  ];
  for(const [name,s]of guardTests)check(name,after.includes(s));
  const acquire=newTop.find(x=>x.name==="acquire_failure_zip").body,inspect=newTop.find(x=>x.name==="inspect_zip").body;
  check("Acquisition body contains no original identity reference",!acquire.includes("ORIGINAL_IDENTITY")&&!acquire.includes("17864633535"));
  check("Single authenticated artifact ZIP request site",(acquire.match(/path \+ "\/zip"/g)||[]).length===1);
  check("Request counter persists before ZIP call",acquire.indexOf('state["new_failure_artifact_acquisitions"] = 1')<acquire.indexOf('path + "/zip"')&&acquire.indexOf('"INSPECTION_STATE.json"')<acquire.indexOf('path + "/zip"'));
  check("Payload parsing does not invoke execution",!/\b(?:eval|exec|subprocess|os\.system|pickle)\s*\(/.test(inspect));
  check("Workflow read-only token and absent persisted credentials",wa.includes("contents: read\n  actions: read")&&wa.includes("persist-credentials: false"));
  check("Workflow original CPU/memory/wall/job caps",["ulimit -v 262144","ulimit -t 30","taskset -c","timeout --signal=TERM --kill-after=5s 120","timeout-minutes: 10"].every(x=>wa.includes(x)));
  check("Workflow syntax gate plus exactly one inspect command",wa.includes("python3 -m py_compile")&&(wa.match(/ --inspect/g)||[]).length===1);
  check("Workflow old execution commands byte-identical",wa.split("\n").filter(x=>!/^(name:|      - name: Inspect only)/.test(x)).join("\n")===wb.split("\n").filter(x=>!/^(name:|      - name: Inspect only)/.test(x)).join("\n"));
  check("Current saved failure exact authority binding",bindingMatches(pin(rec.original_failure.content),bindings.original_saved_failure)&&rec.original_failure.ref===bindings.original_saved_failure.commit&&rec.original_failure.path===bindings.original_saved_failure.path);
  check("Current saved failure actual run/job/head/error",failure.transport_run===failureLiteral.run_id&&failure.transport_job===failureLiteral.job_id&&failure.activation===failureLiteral.head&&failure.diagnostic==="RemoteDisconnected");
  check("Current saved failure no carrier or acquisition count claim",failure.carrier_commit===null&&failure.original_artifact_acquisitions===null&&failure.original_artifact_acquisition_status.startsWith("UNKNOWN"));
  const fa=failure.failure_artifacts.artifacts;
  check("Saved failure artifact is exactly requested wrapper",fa.length===1&&fa[0].id===failureLiteral.id&&fa[0].size_in_bytes===failureLiteral.bytes&&fa[0].digest==="sha256:"+failureLiteral.sha256&&fa[0].workflow_run.id===failureLiteral.run_id&&fa[0].workflow_run.head_sha===failureLiteral.head);
  check("Original native acceptance distinct from archival failure",failure.original_native_acceptance_unchanged===true&&failure.original_native_run===originalLiteral.run_id&&failure.proof_native_commands===0);
  check("Actual frozen request complete body identity",eq(JSON.parse(rec.failed_frozen_request.content),failure.source_controls.request)&&bindingMatches(pin(rec.failed_frozen_request.content),bindings.failed_frozen_request));
  check("Input metadata does not fabricate wrapper custody",bindings.actual_profile16_inspection_run===null&&bindings.actual_failure_wrapper_receipt===null&&bindings.actual_original_artifact_acquisitions===null&&bindings.forbidden_original_artifact_id===17864633535);
  check("Historical root review copied byte-identically",rec["case_HISTORICAL_BASELINE_ROOT_REVIEW.json"].content===rec["baseline_ROOT_CONTROL_REVIEW.json"].content);
  check("Historical root review is not current approval",JSON.parse(rec["baseline_ROOT_CONTROL_REVIEW.json"].content).reviewed_commit!==cfg.snapshot&&rec["current_README.md"].content.includes("historical classifier-case evidence"));
  for(const item of manifest.files){const match=records.find(r=>r.ref===cfg.current&&r.path===item.path);check("Manifest complete actual file "+item.path,!!match&&bindingMatches(pin(match.content),item));}
  check("Manifest fixed scope pending",manifest.source_snapshot===cfg.snapshot&&manifest.actual_wrapper_acquisitions===0&&manifest.actual_original_artifact_acquisition_status==="UNKNOWN"&&manifest.activation_base===null&&manifest.root_control_review===null);
  check("Author static harness correction disclosed without production edit",input.authorChecks.static_harness_correction?.production_source_changed===false&&input.authorChecks.static_harness_correction?.status==="STATIC_HARNESS_ASSERTION_CORRECTED"&&input.authorChecks.checks_passed===70);
  check("Actual source candidate descends from successful baseline",compare.status==="ahead"&&compare.behind_by===0&&compare.merge_base_commit.sha===cfg.baseline&&!compare.too_large);
  const wanted=[...receipt.exact_changed_paths,{path:cfg.prefix+"/profile16-case/READBACK_RECEIPT.json",status:"added"}].sort((a,b)=>a.path.localeCompare(b.path));
  check("Exact six modified and seven added packet paths",eq(compare.files.map(f=>({path:f.filename,status:f.status})).sort((a,b)=>a.path.localeCompare(b.path)),wanted)&&compare.files.filter(f=>f.status==="modified").length===6&&compare.files.filter(f=>f.status==="added").length===7);
  check("No activation workflow in packet diff",compare.files.every(f=>f.filename.startsWith(cfg.prefix+"/")&&!f.filename.startsWith(".github/")));
  check("No inherited live inspector workflow",Array.isArray(input.workflowDirectory)&&input.workflowDirectory.every(f=>f.name!=="research-serotine95-classifier-failure-inspection.yml"));
  return {schema:"p196-r134-profile16-inspector-independent-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,top_level_bindings:functions,execution:{kind:"static text and immutable saved metadata only",python_invocations:0,inspector_invocations:0,failure_wrapper_acquisitions:0,original_artifact_requests:0,original_job_log_requests:0,old_validator_invocations:0,native_proof_calls:0,root_owned_ref_writes:0},counts:{controller_patches:8,workflow_patches:2,metadata_fields:{request:27,original_bindings:38,review_contract:14},top_level_declarations:19,callable_definitions_including_method:18}};
}
