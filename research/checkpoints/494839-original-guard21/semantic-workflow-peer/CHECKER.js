function checkGuard21Workflow(input,H){
 const checks=[],check=(name,ok)=>checks.push({name,pass:!!ok});
 const {parent,current,inverse,interface:it,controller,template,authority}=input;
 for(const [k,raw] of Object.entries({parent,current,controller})){
   const pin=k==="parent"?inverse.parent:k==="current"?inverse.current:it.controller;
   check(k+" full identity",H.equal(H.textPin(raw),pin));
 }
 check("inverse prior whole source",inverse.before_source===parent);
 check("inverse current whole source",inverse.after_source===current);
 let f=parent;
 for(let i=0;i<inverse.operations.length;i++){
   const op=inverse.operations[i];
   check("forward "+i+" exact before",f.slice(op.offset,op.offset+op.before.length)===op.before);
   f=f.slice(0,op.offset)+op.after+f.slice(op.offset+op.before.length);
 }
 check("whole forward inverse",f===current);
 let b=current;
 for(let i=inverse.operations.length-1;i>=0;i--){
   const op=inverse.operations[i];
   check("reverse "+i+" exact after",b.slice(op.offset,op.offset+op.after.length)===op.after);
   b=b.slice(0,op.offset)+op.before+b.slice(op.offset+op.after.length);
 }
 check("whole reverse inverse",b===parent);
 check("thirteen workflow edits",inverse.operations.length===13);
 check("ten exact generation/path renames",inverse.operations.filter(x=>x.before==="guard20"&&x.after==="guard21").length===10);
 check("two exact scope labels",inverse.operations.filter(x=>x.name==="Current workflow label"||x.name==="Current exact scope label").length===2);
 const match=current.match(/^          CONTROLLER_PIN=(.+)$/m);
 check("one controller pin assignment",(current.match(/^          CONTROLLER_PIN=/gm)||[]).length===1);
 check("workflow exact controller identity",!!match&&H.equal(JSON.parse(match[1]),it.controller));
 check("interface workflow identity",H.equal(H.textPin(current),it.workflow));
 check("interface workflow inverse identity",H.equal(H.textPin(JSON.stringify(inverse,null,2)+"\n"),it.workflow_inverse));
 const items=[
  'on:\n  push:\n    branches: [main]',
  'paths:\n      - '+it.physical_paths.activation,
  'permissions:\n  contents: read\n  actions: read',
  'group: p196-root494839-original-guard21-original1',
  'cancel-in-progress: false',
  'if: github.run_attempt == 1',
  'runs-on: ubuntu-24.04',
  'timeout-minutes: 360',
  'GITHUB_TOKEN: ${{ github.token }}',
  'assert os.environ["GITHUB_REPOSITORY"]==REPO',
  'assert os.environ["GITHUB_EVENT_NAME"]=="push"',
  'assert os.environ["GITHUB_REF"]=="refs/heads/main"',
  'assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
  'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',
  'if nxt is not None: nxt.remove_header("Authorization")',
  'with opener.open(req,timeout=60) as response:',
  'raw=response.read(maximum+1)',
  'assert len(raw)<=maximum',
  'act=get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)',
  'assert act["type"]=="file" and act["encoding"]=="base64"',
  'base64.b64decode("".join(act["content"].split()),validate=True)',
  'assert identity(activation_raw)["git_blob"]==act["sha"]',
  'assert activation["controller"]==CONTROLLER_PIN',
  'doc=get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)',
  'assert doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"',
  'assert identity(raw)==CONTROLLER_PIN',
  'root=pathlib.Path(os.environ["RUNNER_TEMP"])',
  '(root/"original-guard21-ACTIVATE.json").write_bytes(activation_raw)',
  '(root/"original-guard21-controller.py").write_bytes(raw)',
  'run: python3 "$RUNNER_TEMP/original-guard21-controller.py"',
  'if: always()',
  'uses: actions/upload-artifact@v4',
  'name: p196-root494839-original-guard21-${{ github.run_id }}-${{ github.run_attempt }}',
  'path: ${{ runner.temp }}/p196-original-guard21-${{ github.run_id }}/',
  'if-no-files-found: error',
  'retention-days: 30'
 ];
 for(const s of items)check("workflow "+s.slice(0,75),current.includes(s));
 check("workflow no old paths",!current.includes("guard20"));
 for(const [k,p] of Object.entries({controller:it.controller,authority:it.authority,manifest:it.manifest,selection:it.selection,workflow:it.workflow}))
   check("disabled template "+k,H.equal(template[k],p));
 check("disabled template status",template.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION");
 check("disabled template no stage",template.stage_commit===null);
 check("disabled template retry false",template.automatic_retry_allowed===false);
 check("disabled authority status",authority.status==="DISABLED_PREPARATION");
 check("disabled authority permission false",authority.execution_authorized===false);
 check("controller disabled plan",controller.includes('PLAN_STATUS="DISABLED_PREPARATION"'));
 check("controller task path",controller.includes('TASK="root494839-original-guard21"'));
 check("controller workflow path",controller.includes('WORKFLOW_PATH="'+it.physical_paths.workflow+'"'));
 check("controller checkpoint path",controller.includes('CHECKPOINT_ROOT="research/checkpoints/494839-original-guard21"'));
 check("controller OUT matches artifact",controller.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard21-"+os.environ["GITHUB_RUN_ID"])'));
 check("controller activation leaf",controller.includes('/"original-guard21-ACTIVATE.json").read_bytes()'));
 check("controller plan gate",controller.includes('require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE","Disabled preparation cannot enter")'));
 check("controller Root authority gate",controller.includes('a["execution_authorized"] is True,"Explicit Root authority"'));
 check("activation exact-field equality",controller.includes('require(activation==expected,"Exact Root activation fields")'));
 check("activation sole parent",controller.includes('[p["sha"] for p in commit["parents"]]==[stage]'));
 check("activation sole added path",controller.includes('len(files)==1 and files[0]["filename"]==ACTIVATION_PATH')&&controller.includes('files[0]["status"]=="added"'));
 check("separate first original run",controller.includes('run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1'));
 check("stage exact workflow check",controller.includes('(WORKFLOW_PATH,activation["workflow"])'));
 check("whole current controller direct launch",current.includes('run: python3 "$RUNNER_TEMP/original-guard21-controller.py"'));
 check("four fixed sources",it.counts.new_guard_sources===4&&it.source_order.length===4);
 check("twenty-four copied providers",it.counts.restored_qualified_objects===24);
 check("twenty-six full types",it.counts.new_public_types===26&&it.source_order.reduce((n,s)=>n+s.imported_type_audit.public_type_count,0)===26);
 check("eighteen labels",it.counts.total_source_ordered_axioms===18&&it.source_order.reduce((n,s)=>n+s.imported_type_audit.audits.length,0)===18);
 check("external named-audit scope",it.counts.external_original_objects===2&&it.counts.external_new_full_public_type_credit===0);
 check("old proof/type replay count",it.counts.old_source_or_type_replays===0);
 check("no held audits",it.counts.quarantined_type_audits===0);
 check("future freeze five fields",it.root_freeze.operations.length===5);
 check("future freeze unchanged source",it.root_freeze.unchanged.includes("Every other controller/workflow/source/driver/data byte"));
 return {schema:"P196_GUARD21_BOUNDED_WORKFLOW_STATIC_CHECKS_V1",scope:"Exact workflow/bootstrap/activation linkage only",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{workflow:0,controller:0,source:0,provider:0,original_endpoint:0,ref:0}};
}