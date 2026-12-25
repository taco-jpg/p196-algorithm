function verifyProfile16FailureInspection(input,built,pin) {
  const checks=[];function check(name,condition){checks.push({name,pass:!!condition});if(!condition)throw Error(name);}
  const old=input.baseline["inspect_failure.py"].content;
  const ow=input.baseline["research-serotine95-classifier-failure-inspection.yml.txt"].content;
  function forward(text,patches){for(const p of patches){check("forward preimage: "+p.reason,text.slice(p.offset,p.offset+p.old.length)===p.old);text=text.slice(0,p.offset)+p.new+text.slice(p.offset+p.old.length);}return text;}
  function inverse(text,patches){for(const p of [...patches].reverse()){if(text.slice(p.offset,p.offset+p.new.length)!==p.new)throw Error("inverse preimage");text=text.slice(0,p.offset)+p.old+text.slice(p.offset+p.new.length);}return text;}
  check("exact eight controller substitutions",built.patches.controller.length===8);
  check("exact two workflow labels",built.patches.workflow.length===2);
  check("complete controller forward",forward(old,built.patches.controller)===built.controller);
  check("complete controller inverse",inverse(built.controller,built.patches.controller)===old);
  check("complete workflow forward",forward(ow,built.patches.workflow)===built.workflow);
  check("complete workflow inverse",inverse(built.workflow,built.patches.workflow)===ow);
  const functions=s=>{const m=[...s.matchAll(/^([ \t]*)def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];return m.map((x,i)=>({name:x[1].length+":"+x[2],body:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}));};
  const a=functions(old),b=functions(built.controller),inventory=[];
  check("complete callable inventory retained",a.length===18&&a.length===b.length&&a.every((x,i)=>x.name===b[i].name));
  for(let i=0;i<a.length;i++){
    let revised=b[i].body,change="none";
    if(a[i].name==="0:preflight"){
      revised=revised.replace('need(request["prior_connector_failure_artifact_acquisitions"] == 0','need(request["prior_connector_failure_artifact_acquisitions"] == 1').replace('need(review["prior_connector_failure_artifact_acquisitions"] == 0','need(review["prior_connector_failure_artifact_acquisitions"] == 1');
      change="Two fixed expected prior-wrapper counts 1 to 0";
    }
    if(a[i].name==="0:main"){
      revised=revised.replace('"failure_artifact": FAILURE_ARTIFACT, "prior_connector_failure_artifact_acquisitions": 0,','"failure_artifact": FAILURE_ARTIFACT, "prior_connector_failure_artifact_acquisitions": 1,').replace('"prior_connector_materialization_file_id": None,','"prior_connector_materialization_file_id": "file_00000000002492a7b943cbed3c7c8dcd",');
      change="Prior count and absent connector materialization only";
    }
    check("protected callable "+a[i].name,revised===a[i].body);
    inventory.push({name:a[i].name,old:pin(a[i].body),new:pin(b[i].body),change});
  }
  for(const name of ["REPO","BRANCH","PACKET","WORKFLOW","TEMPLATE","MAX_API","MAX_MEMBER","MAX_TOTAL","BUDGET"]){
    const pattern=new RegExp("^"+name+" = .*$","m");
    check("unchanged constant "+name,old.match(pattern)[0]===built.controller.match(pattern)[0]);
  }
  check("same Git safe-directory and three memory settings",['"safe.directory=" + str(ROOT)','"core.packedGitWindowSize=8m"','"core.packedGitLimit=32m"','"core.deltaBaseCacheLimit=8m"'].every(x=>built.controller.includes(x)));
  check("same zero-write Git allowlist",built.controller.includes('args[0] in ("rev-parse", "rev-list", "show", "diff", "merge-base")'));
  check("same sole-child and exact two-path activation",built.controller.includes('lineage == [head, request["activation_base"]]')&&built.controller.includes('sorted(changed) == sorted([PACKET + "/REQUEST.json", WORKFLOW])'));
  check("same source and root-review ancestry guards",built.controller.includes('"SOURCE_NOT_ANCESTOR"')&&built.controller.includes('"ROOT_REVIEW_NOT_ANCESTOR"'));
  check("only artifact endpoint is the fixed failure identity",built.controller.includes('path = API + "/actions/artifacts/" + str(FAILURE_ARTIFACT["id"])')&&!/API.*ORIGINAL_IDENTITY/.test(built.controller));
  check("storage strips Authorization and rejects unsafe redirects",built.controller.includes('need(not request.has_header("Authorization"), "STORAGE_AUTHORIZATION_FORBIDDEN")')&&built.controller.includes('for redirect in range(4):'));
  check("exact three regular safe-path ZIP members",built.controller.includes('need(len(infos) == 3, "FAILURE_MEMBER_COUNT")')&&built.controller.includes('"FAILURE_MEMBER_NOT_REGULAR"')&&built.controller.includes('"FAILURE_MEMBER_PATH"'));
  check("RemoteDisconnected and null carrier remain required",built.controller.includes('receipt["error"] == "RemoteDisconnected"')&&built.controller.includes('receipt["carrier_commit"] is None'));
  check("recorded original acquisition phase remains observed",built.controller.includes('receipt["stage"] in STAGES and receipt["artifact_download_attempts"] in (0, 1)'));
  check("no existing original proof ZIP rehash claim",built.controller.includes('"original_native_artifact_body_rehashed_by_this_reader": False'));
  check("no inherited classifier materialization identifier",!built.controller.includes("file_00000000002492a7b943cbed3c7c8dcd"));
  check("same read-only workflow permissions",built.workflow.includes("contents: read\n  actions: read"));
  check("same memory CPU wall and outer caps",["ulimit -v 262144","ulimit -t 30","timeout --signal=TERM --kill-after=5s 120","timeout-minutes: 10"].every(x=>built.workflow.includes(x)));
  check("one inspection invocation plus syntax gate",built.workflow.split(" --inspect").length-1===1&&built.workflow.includes("python3 -m py_compile"));
  check("same fixed branch and concurrency",built.workflow.includes("branches: [research/serotine95-classifier-failure-inspection-20261224]")&&built.workflow.includes("group: p196-serotine95-classifier-failure-inspection"));
  check("request remains inactive",built.request.status==="UNFROZEN"&&built.request.activation_base===null&&built.request.root_control_review===null);
  check("no prior wrapper acquisition and no fabricated materialization",built.request.prior_connector_failure_artifact_acquisitions===0&&built.request.prior_connector_file_id===null&&built.request.planned_failure_artifact_acquisitions===1);
  check("zero original requests native calls and mutations",["original_artifact_requests","native_proof_commands","git_mutations"].every(k=>built.request[k]===0));
  check("exact controller and template request pins",JSON.stringify(built.request.controller)===JSON.stringify(pin(built.controller))&&JSON.stringify(built.request.workflow_template)===JSON.stringify(pin(built.workflow)));
  check("genuine frozen original transport request",JSON.stringify(input.frozenRequest.parsed)===JSON.stringify(input.failureRecord.source_controls.request));
  check("saved actual run job activation and null carrier",input.failureRecord.transport_run===input.cfg.failure.run_id&&input.failureRecord.transport_job===input.cfg.failure.job_id&&input.failureRecord.activation===input.cfg.failure.head&&input.failureRecord.carrier_commit===null);
  check("saved artifact identity",input.failureRecord.failure_artifacts.artifacts.some(x=>x.id===input.cfg.failure.id&&x.size_in_bytes===input.cfg.failure.bytes&&x.digest==="sha256:"+input.cfg.failure.sha256&&x.workflow_run.head_sha===input.cfg.failure.head));
  check("original acquisition status still unknown",input.failureRecord.original_artifact_acquisitions===null&&input.failureRecord.original_artifact_acquisition_status.startsWith("UNKNOWN"));
  check("native acceptance remains separate",input.failureRecord.original_native_acceptance_unchanged===true&&input.failureRecord.original_native_run===built.original.run_id);
  check("contract retains exact existing review schema",built.contract.required_review_schema===input.baseline["CONTROL_REVIEW_CONTRACT.json"].parsed.required_review_schema);
  check("contract demands prior zero and fresh root review",built.contract.prior_connector_failure_artifact_acquisitions===0&&built.contract.actual_review_received===false&&built.contract.root_control_review===null);
  return {schema:"p196-profile16-failure-inspection-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,protected_callables:inventory,
    execution_scope:"Static text, exact forward/inverse, and saved-metadata checks only. No Python invocation, ZIP acquisition, original validator, native proof or root ref mutation.",
    inspection_not_executed:true,original_profile_artifact_acquisition_status:"UNKNOWN_PENDING_GENUINE_RECEIPT"};
}
