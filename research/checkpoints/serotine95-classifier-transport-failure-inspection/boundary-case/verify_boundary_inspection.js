function verifyBoundaryFailureInspection(input,built,pin) {
  const checks=[];function check(name,condition){checks.push({name,pass:!!condition});if(!condition)throw Error(name);}
  const old=input.baseline["inspect_failure.py"].content;
  const oldWorkflow=input.baseline["research-serotine95-classifier-failure-inspection.yml.txt"].content;
  function forward(text,patches){for(const p of patches){check("forward preimage: "+p.reason,text.slice(p.offset,p.offset+p.old.length)===p.old);text=text.slice(0,p.offset)+p.new+text.slice(p.offset+p.old.length);}return text;}
  function inverse(text,patches){for(const p of [...patches].reverse()){check("inverse preimage: "+p.reason,text.slice(p.offset,p.offset+p.new.length)===p.new);text=text.slice(0,p.offset)+p.old+text.slice(p.offset+p.new.length);}return text;}
  check("exact five controller substitutions",built.patches.controller.length===5);
  check("exact two workflow display substitutions",built.patches.workflow.length===2);
  check("complete controller forward",forward(old,built.patches.controller)===built.controller);
  check("complete controller inverse",inverse(built.controller,built.patches.controller)===old);
  check("complete workflow forward",forward(oldWorkflow,built.patches.workflow)===built.workflow);
  check("complete workflow inverse",inverse(built.workflow,built.patches.workflow)===oldWorkflow);
  const functions=s=>{const m=[...s.matchAll(/^([ \t]*)def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];return m.map((x,i)=>({name:x[1].length+":"+x[2],body:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}));};
  const a=functions(old),b=functions(built.controller),inventory=[];
  check("complete 18-callable inventory retained",a.length===18&&a.length===b.length&&a.every((x,i)=>x.name===b[i].name));
  for(let i=0;i<a.length;i++){
    let revised=b[i].body,change="none";
    if(a[i].name==="0:inspect_zip"){
      revised=revised.replace('receipt["error"] == "API_HTTP_422"','receipt["error"] == "RemoteDisconnected"');
      change="Exact observed failure-error literal only";
    }
    check("protected callable "+a[i].name,revised===a[i].body);
    inventory.push({name:a[i].name,old:pin(a[i].body),new:pin(b[i].body),change});
  }
  for(const name of ["REPO","BRANCH","PACKET","WORKFLOW","TEMPLATE","HERE","ROOT","API","MAX_API","MAX_MEMBER","MAX_TOTAL","BUDGET"]){
    const pattern=new RegExp("^"+name+" = .*$","m");
    check("unchanged constant "+name,old.match(pattern)[0]===built.controller.match(pattern)[0]);
  }
  check("same complete stage allowlist",old.match(/^STAGES = \{[\s\S]*?^\}/m)[0]===built.controller.match(/^STAGES = \{[\s\S]*?^\}/m)[0]);
  check("fixed original identity from actual frozen transport request",JSON.stringify(JSON.parse(built.controller.match(/^ORIGINAL_IDENTITY = (\{[\s\S]*?^\})/m)[1]))===JSON.stringify(input.frozenRequest.parsed.original));
  check("fixed failure identity from saved artifact metadata",JSON.stringify(JSON.parse(built.controller.match(/^FAILURE_ARTIFACT = (\{[\s\S]*?^\})/m)[1]))===JSON.stringify(input.cfg.failure));
  check("same read-only Git verb allowlist",built.controller.includes('args[0] in ("rev-parse", "rev-list", "show", "diff", "merge-base")'));
  check("same Git safe-directory and three memory settings",['"safe.directory=" + str(ROOT)','"core.packedGitWindowSize=8m"','"core.packedGitLimit=32m"','"core.deltaBaseCacheLimit=8m"'].every(x=>built.controller.includes(x)));
  check("same sole-child and exact two-path activation",built.controller.includes('lineage == [head, request["activation_base"]]')&&built.controller.includes('sorted(changed) == sorted([PACKET + "/REQUEST.json", WORKFLOW])'));
  check("same source and root-review ancestry guards",built.controller.includes('"SOURCE_NOT_ANCESTOR"')&&built.controller.includes('"ROOT_REVIEW_NOT_ANCESTOR"'));
  check("only fixed failure-artifact endpoint is requested",built.controller.includes('path = API + "/actions/artifacts/" + str(FAILURE_ARTIFACT["id"])')&&!/API.*ORIGINAL_IDENTITY/.test(built.controller));
  check("one-shot acquisition counter is unchanged",built.controller.includes('need(state["new_failure_artifact_acquisitions"] == 0, "DUPLICATE_FAILURE_ARTIFACT_REQUEST")'));
  check("unchanged redirect limit and authorization stripping",built.controller.includes('for redirect in range(4):')&&built.controller.includes('need(not request.has_header("Authorization"), "STORAGE_AUTHORIZATION_FORBIDDEN")'));
  check("exact three bounded regular members",['need(len(infos) == 3, "FAILURE_MEMBER_COUNT")','"FAILURE_MEMBER_NOT_REGULAR"','"FAILURE_MEMBER_PATH"','"FAILURE_EXPANDED_SIZE"'].every(x=>built.controller.includes(x)));
  check("exact observed API error and null carrier",built.controller.includes('receipt["error"] == "API_HTTP_422"')&&built.controller.includes('receipt["carrier_commit"] is None')&&!built.controller.includes('receipt["error"] == "RemoteDisconnected"'));
  check("phase and original request count remain observed",built.controller.includes('receipt["stage"] in STAGES and receipt["artifact_download_attempts"] in (0, 1)'));
  check("no independent original ZIP byte-check claim",built.controller.includes('"original_native_artifact_body_rehashed_by_this_reader": False'));
  check("all original member bytes exposed",built.controller.includes('print("ORIGINAL_FAILURE_MEMBER_BYTES "')&&built.controller.includes('for name, data in members.items()'));
  check("unchanged narrow partial-entry bound",built.controller.includes('len(partial["created"]) <= 280'));
  check("larger original transport cap is disclosed separately",input.transport.content.includes("MAX_FILES=296")&&input.bindings.inspection_limits.partial_blob_descriptor_count===280&&input.bindings.original_transport_limits.carrier_file_count===296);
  check("same workflow read-only permissions",built.workflow.includes("contents: read\n  actions: read"));
  check("same memory CPU wall and outer limits",["ulimit -v 262144","ulimit -t 30","timeout --signal=TERM --kill-after=5s 120","timeout-minutes: 10"].every(x=>built.workflow.includes(x)));
  check("exact one inspection invocation plus syntax gate",built.workflow.split(" --inspect").length-1===1&&built.workflow.includes("python3 -m py_compile"));
  check("same rail and concurrency",built.workflow.includes("branches: [research/serotine95-classifier-failure-inspection-20261224]")&&built.workflow.includes("group: p196-serotine95-classifier-failure-inspection"));
  check("inactive request has no root freeze",built.request.status==="UNFROZEN"&&built.request.activation_base===null&&built.request.root_control_review===null);
  check("no prior wrapper acquisition",built.request.prior_connector_failure_artifact_acquisitions===0&&built.request.prior_connector_file_id===null&&built.request.planned_failure_artifact_acquisitions===1);
  check("zero original requests native commands and mutations",["original_artifact_requests","native_proof_commands","git_mutations"].every(k=>built.request[k]===0));
  check("exact request controller and workflow pins",JSON.stringify(built.request.controller)===JSON.stringify(pin(built.controller))&&JSON.stringify(built.request.workflow_template)===JSON.stringify(pin(built.workflow)));
  check("genuine original frozen transport",input.frozenRequest.parsed.status==="FROZEN"&&input.frozenRequest.parsed.schema==="p196-r95-fixed-original-archive-request-v1");
  check("frozen transport hashes actual controller",input.frozenRequest.parsed.controller_sha256===input.transport.pin.sha256);
  check("saved run job activation and null carrier",input.failureRecord.run_id===input.cfg.failure.run_id&&input.failureRecord.job_id===input.cfg.failure.job_id&&input.failureRecord.activation===input.cfg.failure.head&&input.failureRecord.carrier_commit===null);
  check("saved artifact size digest run and head",input.failureRecord.artifact_metadata.artifacts.some(x=>x.id===input.cfg.failure.id&&x.size_in_bytes===input.cfg.failure.bytes&&x.digest==="sha256:"+input.cfg.failure.sha256&&x.workflow_run.id===input.cfg.failure.run_id&&x.workflow_run.head_sha===input.cfg.failure.head));
  check("saved API error is actual",input.failureRecord.status==="FAILED_API_HTTP_422_DIAGNOSTIC_PENDING"&&input.failureRecord.original_terminal_log.includes("API_HTTP_422"));
  check("original acquisition count remains unknown",input.failureRecord.original_native_artifact_acquisition_count==="REQUIRES_SAVED_FAILURE_RECEIPT"&&input.bindings.actual_original_artifact_acquisitions===null);
  check("original acceptance remains separate",input.failureRecord.original_native_run===built.original.run_id&&input.failureRecord.mathematical_acceptance==="UNCHANGED_ORIGINAL_THREE_MODULES_ACCEPTED");
  check("exact current review schema retained",built.contract.required_review_schema===input.baseline["CONTROL_REVIEW_CONTRACT.json"].parsed.required_review_schema);
  check("fresh current root review is pending",built.contract.actual_review_received===false&&built.contract.root_control_review===null&&built.contract.activation_base===null);
  check("historical review exact identity",input.historicalReview.pin.bytes===51394&&input.historicalReview.pin.git_blob==="77029aaa56683a8dce4f20a351a0941203209f9b"&&input.historicalReview.pin.sha256==="9504f57c9ac32ede5b70e8dc22c288a7b27518b4e542a4fb172b7e3b09b9684f");
  check("baseline workflow is retired",!input.workflowInventory.some(x=>x.name==="research-serotine95-classifier-failure-inspection.yml"));
  check("complete baseline workflow inventory",input.workflowInventory.length===74);
  return {schema:"p196-boundary-failure-inspection-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,protected_callables:inventory,
    execution_scope:"Static text, exact forward/inverse, and saved-metadata checks only. No Python invocation, failure-wrapper or original artifact acquisition, original validator, native proof or root ref mutation.",
    inspection_not_executed:true,original_artifact_acquisition_status:"UNKNOWN_PENDING_GENUINE_RECEIPT"};
}
