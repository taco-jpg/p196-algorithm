function checkGuard9Workflow(H,input) {
 const checks=[], check=(id,ok)=>checks.push({id,pass:!!ok});
 const {parent,workflow,controller,inverse,iface,template,pins}=input;
 for(const [key,raw] of Object.entries({parent,workflow,controller}))check("hash."+key,H.equal(H.textPin(raw),pins[key]));
 check("inverse.old_pin",H.equal(inverse.before.source,pins.parent));
 check("inverse.new_pin",H.equal(inverse.after.source,pins.workflow));
 check("inverse.old_whole",inverse.before.source_text===parent);
 check("inverse.new_whole",inverse.after.source_text===workflow);
 check("inverse.operation_count",inverse.operations.length===12);
 let f=parent;const offsets=[];
 for(let i=0;i<inverse.operations.length;i++){
  const x=inverse.operations[i];check("forward.region."+i,f.slice(x.at_utf16,x.at_utf16+x.before.length)===x.before);
  offsets.push(x);f=f.slice(0,x.at_utf16)+x.after+f.slice(x.at_utf16+x.before.length);
 }
 check("inverse.forward_whole",f===workflow);
 let r=workflow;
 for(let i=offsets.length-1;i>=0;i--){
  const x=offsets[i];check("reverse.region."+i,r.slice(x.at_utf16,x.at_utf16+x.after.length)===x.after);
  r=r.slice(0,x.at_utf16)+x.before+r.slice(x.at_utf16+x.after.length);
 }
 check("inverse.reverse_whole",r===parent);
 check("interface.controller",H.equal(iface.current.controller,pins.controller));
 check("interface.workflow",H.equal(iface.current.workflow,pins.workflow));
 check("interface.inverse",H.equal(iface.inverses.workflow,pins.inverse));
 check("interface.template",H.equal(iface.current.template,pins.template));
 for(const k of ["controller","authority","manifest","selection","workflow"])
  check("template."+k,H.equal(template[k],iface.current[k]));
 check("template.disabled",template.status==="DISABLED_AWAITING_ROOT_ACTIVATION");
 check("template.pending_stage",template.stage_commit==="ROOT_STAGE_COMMIT_PENDING");
 check("template.no_retry",template.automatic_retry_allowed===false);
 check("interface.parent_workflow",H.equal(iface.historical_guard8_control.workflow,pins.parent));
 const wp=workflow.match(/^\s*CONTROLLER_PIN=(.+)$/m);
 check("bootstrap.controller_literal",!!wp&&H.equal(JSON.parse(wp[1]),pins.controller));
 const anchors=[
  "branches: [main]",
  "research/checkpoints/494839-original-guard9/ACTIVATE.json",
  "contents: read","actions: read","cancel-in-progress: false",
  "if: github.run_attempt == 1","runs-on: ubuntu-24.04","timeout-minutes: 360",
  'assert os.environ["GITHUB_REPOSITORY"]==REPO',
  'assert os.environ["GITHUB_EVENT_NAME"]=="push"',
  'assert os.environ["GITHUB_REF"]=="refs/heads/main"',
  'assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
  'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',
  'if nxt is not None: nxt.remove_header("Authorization")',
  '"https://api.github.com/repos/"+REPO+"/"+path',
  'with opener.open(req,timeout=60) as response:',
  'raw=response.read(maximum+1)','assert len(raw)<=maximum',
  'act=get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)',
  'assert act["type"]=="file" and act["encoding"]=="base64"',
  'activation_raw=base64.b64decode("".join(act["content"].split()),validate=True)',
  'assert identity(activation_raw)["git_blob"]==act["sha"]',
  'assert activation["controller"]==CONTROLLER_PIN',
  'doc=get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)',
  'assert doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"',
  'raw=base64.b64decode("".join(doc["content"].split()),validate=True)',
  'assert identity(raw)==CONTROLLER_PIN',
  '(root/"original-guard9-ACTIVATE.json").write_bytes(activation_raw)',
  '(root/"original-guard9-controller.py").write_bytes(raw)',
  'run: python3 "$RUNNER_TEMP/original-guard9-controller.py"',
  "if: always()","uses: actions/upload-artifact@v4",
  'name: p196-root494839-original-guard9-${{ github.run_id }}-${{ github.run_attempt }}',
  'path: ${{ runner.temp }}/p196-original-guard9-${{ github.run_id }}/',
  "if-no-files-found: error","retention-days: 30"
 ];
 anchors.forEach((a,i)=>check("workflow.anchor."+i,workflow.includes(a)));
 check("bootstrap.no_checkout",!workflow.includes("actions/checkout"));
 check("bootstrap.read_only_permissions",!/\bwrite\b/.test(workflow.slice(workflow.indexOf("permissions:"),workflow.indexOf("concurrency:"))));
 check("bootstrap.only_two_gets",(workflow.match(/^\s*(?:act|doc)=get\(/gm)||[]).length===2);
 check("workflow.single_controller_run",(workflow.match(/run: python3 /g)||[]).length===1);
 const cAnchors=[
  'WORKFLOW_PATH=".github/workflows/research-494839-original-guard9-once.yml"',
  'CHECKPOINT_ROOT="research/checkpoints/494839-original-guard9"',
  'ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"',
  'PLAN_STATUS="DISABLED_PREPARATION_ONLY"',
  'OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard9-"+os.environ["GITHUB_RUN_ID"])',
  'raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard9-ACTIVATE.json").read_bytes()',
  'require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No workflow retry")',
  'require(isinstance(files,list) and len(files)==1 and files[0]["filename"]==ACTIVATION_PATH and'
 ];
 cAnchors.forEach((a,i)=>check("controller.path_boundary."+i,controller.includes(a)));
 check("freeze.five_fields",iface.freeze.assignments===5&&iface.freeze.order.length===5);
 check("freeze.workflow_only_controller_pin",iface.freeze.order.filter(x=>x.artifact==="workflow").length===1&&iface.freeze.order.find(x=>x.artifact==="workflow").assignment==="CONTROLLER_PIN");
 check("activation.push",iface.activation.event==="push");
 check("activation.main",iface.activation.ref==="refs/heads/main");
 check("activation.first_attempt",iface.activation.run_attempt===1);
 check("activation.only_added_path",iface.activation.child_diff==="Exactly one added ACTIVATE.json at the current activation path");
 check("activation.no_author_activation",iface.activation.activation_not_in_author_map===true);
 check("scope.five_sources",iface.counts.new_guard_sources===5);
 check("scope.same_one_quarantine",iface.counts.quarantined_original_objects===1&&iface.counts.quarantined_proof_source_recompilations===0);
 check("scope.types37",iface.counts.new_public_types===37);
 check("scope.no_author_execution",iface.source_or_provider_execution===0&&iface.ref_actions===0);
 return {schema:"P196_GUARD9_WORKFLOW_INDEPENDENT_STATIC_CHECKS_V1",checks,check_count:checks.length,findings:checks.filter(x=>!x.pass),controller_or_workflow_execution:0,endpoint_requests:0};
}