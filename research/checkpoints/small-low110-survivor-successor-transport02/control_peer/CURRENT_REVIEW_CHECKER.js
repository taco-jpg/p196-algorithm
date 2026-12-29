function reviewTransport02(files, manifest, sidecar, desc, old, H) {
  const checks=[];
  function check(id,pass,detail){const x={id,pass:!!pass};if(detail!==undefined)x.detail=detail;checks.push(x);}
  const same=(a,b)=>H.canon(a)===H.canon(b);
  const pinSame=(actual,want)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>actual[k]===want[k]);
  const root=desc.overlay_root+"/";
  for(const row of manifest){
    const body=files[row.path],actual=H.fingerprint(body);
    const rb=sidecar.rows.find(x=>x.path===root+row.path);
    check("whole/"+row.path,typeof body==="string"&&pinSame(actual,row)&&rb&&pinSame(actual,rb),{actual});
  }
  check("whole/exact16",manifest.length===16&&Object.keys(files).length===16&&new Set(manifest.map(x=>x.path)).size===16);
  const pairs=[
    ["workflow","baseline/HOSTED_WORKFLOW.yml.txt",old.workflow],
    ["template","baseline/ACTIVATION.TEMPLATE.json",old.template],
    ["inputs","baseline/INPUT_BINDINGS.json",old.inputs],
    ["runner","baseline/HOSTED_RUNNER.py",old.runner],
    ["peer","baseline/CURRENT_CONTROL_REVIEW.json",old.peer]
  ];
  for(const [name,path,text] of pairs)check("baseline/current-reviewed-"+name,files[path]===text);
  const delta=JSON.parse(files["TRANSPORT02_DELTA.json"]);
  let wf=files["baseline/HOSTED_WORKFLOW.yml.txt"];
  check("workflow/exact-two-groups",delta.workflow.groups.length===2);
  for(let i=0;i<delta.workflow.groups.length;i++){
    const op=delta.workflow.groups[i];check("workflow/forward-preimage-"+i,wf.split(op.before).length-1===1);wf=wf.replace(op.before,op.after);
  }
  check("workflow/whole-forward",wf===files["current/HOSTED_WORKFLOW.yml.txt"]);
  for(let i=delta.workflow.groups.length-1;i>=0;i--){
    const op=delta.workflow.groups[i];check("workflow/inverse-preimage-"+i,wf.split(op.after).length-1===1);wf=wf.replace(op.after,op.before);
  }
  check("workflow/whole-inverse",wf===files["baseline/HOSTED_WORKFLOW.yml.txt"]);
  check("workflow/before-after-pins",pinSame(H.fingerprint(wf),delta.workflow.before)&&pinSame(H.fingerprint(files["current/HOSTED_WORKFLOW.yml.txt"]),delta.workflow.after));
  for(const rec of delta.metadata){
    const before=files["baseline/"+rec.path],after=files["current/"+rec.path];
    check("metadata/pins-"+rec.path,pinSame(H.fingerprint(before),rec.before)&&pinSame(H.fingerprint(after),rec.after));
    let value=JSON.parse(before);
    for(let i=0;i<rec.changes.length;i++){
      const op=rec.changes[i];let p=value;for(const k of op.path.slice(0,-1))p=p[k];const k=op.path.at(-1);
      check("metadata/forward-preimage-"+rec.path+"-"+i,same(p[k],op.before));p[k]=op.after;
    }
    check("metadata/whole-forward-"+rec.path,JSON.stringify(value,null,2)+"\n"===after);
    for(let i=rec.changes.length-1;i>=0;i--){
      const op=rec.changes[i];let p=value;for(const k of op.path.slice(0,-1))p=p[k];const k=op.path.at(-1);
      check("metadata/inverse-preimage-"+rec.path+"-"+i,same(p[k],op.after));p[k]=op.before;
    }
    check("metadata/whole-inverse-"+rec.path,JSON.stringify(value,null,2)+"\n"===before);
  }
  check("metadata/only-template-sha-and-two-input-pins",delta.metadata.length===2&&same(delta.metadata[0].changes.map(x=>x.path),[["approved_workflow_sha256"]])&&same(delta.metadata[1].changes.map(x=>x.path),[["pins","workflow"],["pins","activation_template"]]));
  const current=files["current/HOSTED_WORKFLOW.yml.txt"],t=JSON.parse(files["current/ACTIVATION.TEMPLATE.json"]),i=JSON.parse(files["current/INPUT_BINDINGS.json"]);
  check("pins/current-workflow",t.approved_workflow_sha256===H.fingerprint(current).sha256&&pinSame(i.pins.workflow,H.fingerprint(current)));
  check("pins/current-template",pinSame(i.pins.activation_template,H.fingerprint(files["current/ACTIVATION.TEMPLATE.json"])));
  check("authority/still-disabled",t.enabled===false&&t.task===null&&t.activation_id===null&&Object.values(i.authority).every(x=>x===null)&&desc.authority.native===false);
  check("actor/still797",i.required_actual_actor.owner==="bowen"&&i.required_actual_actor.agentNumber===797);
  check("resource/outer14-and13-unchanged",current.includes("timeout-minutes: 14")&&current.includes("timeout-minutes: 13")&&same(i.resources,JSON.parse(old.inputs).resources));
  check("retry/four-openings",current.includes("for attempt in range(1,5):"));
  check("retry/exact-transient-statuses",current.includes("if error.code not in (429,502,503,504) or attempt==4:"));
  check("retry/fallback10-20-40",current.includes("delay=10*2**(attempt-1)"));
  check("retry/numeric-header",current.includes('re.fullmatch(r"[0-9]+",retry_after)')&&current.includes("requested=int(retry_after)"));
  check("retry/date-and-zone",current.includes("parsed=email.utils.parsedate_to_datetime(retry_after)")&&current.includes("if parsed.tzinfo is None:")&&current.includes('raise ValueError("Retry-After date lacks timezone") from error'));
  check("retry/respects-requested-delay",current.includes("requested=max(0,parsed.timestamp()-time.time())")&&current.includes("delay=max(delay,requested)"));
  check("retry/global120-opening-and-wait-eligibility",(current.match(/started\+120\*10\*\*9-time\.monotonic_ns\(\)/g)||[]).length===2&&current.includes("if remaining<=0:")&&current.includes("if delay>=remaining:"));
  check("retry/open-timeout-bounded",current.includes("urllib.request.urlopen(url,timeout=min(40,remaining))"));
  check("retry/error-close-before-sleep",current.includes('error.close()\n                      save()\n                      time.sleep(delay)'));
  check("retry/success-break-before-hashes",current.includes("data=response.read(limit+1)\n                      break")&&current.includes("assert len(data)<=limit"));
  check("retry/narrow-exception",current.includes("except urllib.error.HTTPError as error:")&&!delta.workflow.groups[1].after.includes("except BaseException"));
  check("retry/unchanged-url-and-ref-controls",current.includes('url="https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+sha+"/"+path')&&current.includes('assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"')&&current.includes('assert os.environ["GITHUB_REF_NAME"]=="p196-custody/f86-v163-recovery"'));
  check("retry/unchanged-evidence-always",current.includes("if: always()")&&current.includes("if-no-files-found: error")&&current.includes("permissions: {}"));
  check("retry/no-secret-or-alternate-provider-addition",!/\bAuthorization\b|GITHUB_TOKEN|github\.token|https?:\/\//.test(delta.workflow.groups[1].after));
  const failure=JSON.parse(files["failure/ROOT_BOOTSTRAP_FAILURE.json"]);
  check("failure/actual-pre-controller429",failure.run_id===52527524643&&failure.job_id===162512283135&&failure.native_controller_started===false&&failure.Lean_stages_started===0&&failure.provider_stages_started===0&&failure.source_repair_status==="UNTESTED");
  check("failure/original-log-preserved",files["failure/ACTUAL_JOB.log"].includes("HTTP Error 429: Too Many Requests")&&files["failure/ACTUAL_JOB.log"].includes("With the provided path, there will be 3 files uploaded"));
  check("failure/transport-cost-unknown-not-zero",failure.bootstrap_transport_seconds===null&&failure.native_whole_wrapper_seconds==="0"&&failure.bootstrap_transport_qualification.includes("Zero refers only"));
  check("failure/original-artifact-pins",failure.artifact.id===18145654952&&failure.artifact.bytes===153892&&failure.artifact.sha256==="c373359d91d8efe409d550e77c747cfa6ebf6b277ec802e70f654dea8ff0fa4b");
  check("failure/known-ledger-retained",failure.known_native_lower_bound_seconds==="5686.9753128979926"&&failure.exact_total_seconds===null&&failure.old70705==="INTERRUPTED_UNKNOWN"&&failure.unknown_remainder==="UNQUANTIFIED");
  check("deadline/no-hard120-kill-added",!delta.workflow.groups[1].after.includes("subprocess")&&!delta.workflow.groups[1].after.includes("signal.")&&!delta.workflow.groups[1].after.includes("os.kill"));
  check("accounting/original-start-feeds-unchanged-budget",old.runner.includes('self.start_ns = bootstrap["started_monotonic_ns"]')&&old.runner.includes("return self.start_ns + RUNNER_BUDGET_NS - time.monotonic_ns()")&&current.includes("started=time.monotonic_ns()"));
  return {schema:"p196-228r1-transport02-independent-static-control-comparisons-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),old215_or1228_or116_or65_suites_executed:0,workflow_or_native_or_network_retry_executed:0};
}
