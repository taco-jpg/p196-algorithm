function checkGuard14Workflow(d,H) {
 const rows=[];const check=(id,ok)=>rows.push({id,pass:!!ok});
 const i=JSON.parse(d.interface),t=JSON.parse(d.template),inv=JSON.parse(d.inverse);
 const assignment=(s,n)=>{const m=s.match(new RegExp("^"+n+"=(.*)$","m"));if(!m)throw Error(n);return JSON.parse(m[1]);};
 const pyfun=(s,n)=>{let p=s.indexOf("def "+n+"(");if(p<0)return null;let q=s.indexOf("\ndef ",p+1);return s.slice(p,q<0?s.length:q);};
 const block=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
 for(const k of ["workflow","parent","controller","parent_controller","interface","template","inverse"])
   check("identity."+k,H.equal(H.textPin(d[k]),d.pins[k]));
 check("inverse.before.pin",H.equal(inv.before,d.pins.parent));
 check("inverse.after.pin",H.equal(inv.after,d.pins.workflow));
 check("inverse.before.full",inv.before_source===d.parent);
 check("inverse.after.full",inv.after_source===d.workflow);
 check("inverse.twelve.operations",inv.operations.length===12);
 let f=d.parent;
 inv.operations.forEach((o,j)=>{
   check("inverse.forward."+j+".span",f.slice(o.before_start_utf16,o.before_start_utf16+o.before.length)===o.before);
   f=f.slice(0,o.before_start_utf16)+o.after+f.slice(o.before_start_utf16+o.before.length);
 });
 check("inverse.forward.complete",f===d.workflow);
 let r=d.workflow;
 [...inv.operations].reverse().forEach((o,j)=>{
   check("inverse.reverse."+j+".span",r.slice(o.after_start_utf16,o.after_start_utf16+o.after.length)===o.after);
   r=r.slice(0,o.after_start_utf16)+o.before+r.slice(o.after_start_utf16+o.after.length);
 });
 check("inverse.reverse.complete",r===d.parent);
 const code=d.workflow;
 const exact=[
  ["trigger","on:\n  push:\n    branches: [main]\n    paths:\n      - "+i.activation_path],
  ["permissions","permissions:\n  contents: read\n  actions: read"],
  ["concurrency","group: p196-root494839-original-guard14-original1\n  cancel-in-progress: false"],
  ["attempt","if: github.run_attempt == 1"],["runner","runs-on: ubuntu-24.04"],
  ["timeout","timeout-minutes: 360"],
  ["repo",'assert os.environ["GITHUB_REPOSITORY"]==REPO'],
  ["event",'assert os.environ["GITHUB_EVENT_NAME"]=="push"'],
  ["ref",'assert os.environ["GITHUB_REF"]=="refs/heads/main"'],
  ["attempt.assert",'assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"'],
  ["redirect.https",'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")'],
  ["redirect.auth",'if nxt is not None: nxt.remove_header("Authorization")'],
  ["api.host",'"https://api.github.com/repos/"+REPO+"/"+path'],
  ["read.limit","raw=response.read(maximum+1)"],["read.bound","assert len(raw)<=maximum"],
  ["read.timeout","opener.open(req,timeout=60)"],
  ["activation.head",'get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)'],
  ["activation.file",'assert act["type"]=="file" and act["encoding"]=="base64"'],
  ["activation.identity",'assert identity(activation_raw)["git_blob"]==act["sha"]'],
  ["activation.controller",'assert activation["controller"]==CONTROLLER_PIN'],
  ["controller.read",'get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)'],
  ["controller.sha",'assert doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"'],
  ["controller.identity",'assert identity(raw)==CONTROLLER_PIN'],
  ["controller.path",'(root/"original-guard14-controller.py").write_bytes(raw)'],
  ["activation.path",'(root/"original-guard14-ACTIVATE.json").write_bytes(activation_raw)'],
  ["command",'run: python3 "$RUNNER_TEMP/original-guard14-controller.py"'],
  ["artifact.always","if: always()"],["artifact.action","uses: actions/upload-artifact@v4"],
  ["artifact.name","name: p196-root494839-original-guard14-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}"],
  ["artifact.path","path: "+"$"+"{{ runner.temp }}/p196-original-guard14-"+"$"+"{{ github.run_id }}/"],
  ["artifact.absent","if-no-files-found: error"],["artifact.retention","retention-days: 30"]
 ];
 exact.forEach(([n,s])=>check("workflow."+n,code.includes(s)));
 check("workflow.only.three.steps",(code.match(/^      - name:/gm)||[]).length===3);
 check("workflow.no.checkout",!code.includes("actions/checkout"));
 check("workflow.no.dispatch",!code.includes("workflow_dispatch"));
 check("workflow.no.write.permission",!code.includes(": write"));
 check("workflow.validated.base64",(code.match(/validate=True/g)||[]).length===2);
 check("bootstrap.redirect.literal",block(d.parent,"          class SafeRedirect","          def get")===block(code,"          class SafeRedirect","          def get"));
 check("bootstrap.get.literal",block(d.parent,"          def get","          def identity").replaceAll("guard13","guard14")===block(code,"          def get","          def identity"));
 check("bootstrap.identity.literal",block(d.parent,"          def identity","          act=get")===block(code,"          def identity","          act=get"));
 const cp=JSON.parse(code.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]);
 check("controller.pin",H.equal(cp,d.pins.controller));
 check("interface.controller",H.equal(i.controller,cp));
 check("interface.workflow",H.equal(i.workflow,d.pins.workflow));
 check("interface.template",H.equal(i.activation_template,d.pins.template));
 for(const k of ["controller","authority","manifest","selection","workflow"])
   check("template."+k,H.equal(t[k],i[k]));
 check("template.disabled",t.status==="DISABLED_TEMPLATE_NOT_EXECUTION_AUTHORITY");
 check("template.no.retry",t.automatic_retry_allowed===false);
 check("controller.disabled",assignment(d.controller,"PLAN_STATUS")==="DISABLED_AWAITING_ROOT_FREEZE");
 check("controller.task",assignment(d.controller,"TASK")===i.task);
 check("controller.repo",assignment(d.controller,"REPO")===i.repository);
 check("controller.checkpoint",assignment(d.controller,"CHECKPOINT_ROOT")===i.checkpoint_root);
 check("controller.workflow.path",assignment(d.controller,"WORKFLOW_PATH")===i.workflow_path);
 check("controller.authority",H.equal(assignment(d.controller,"AUTHORITY_PIN"),i.authority));
 check("controller.manifest",H.equal(assignment(d.controller,"MANIFEST_PIN"),i.manifest));
 check("guard.literal",pyfun(d.parent_controller,"activation_guard").replaceAll("guard13","guard14")===pyfun(d.controller,"activation_guard"));
 const ag=pyfun(d.controller,"activation_guard");
 for(const [n,s] of [
 ["status",'PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],
 ["authority",'a["execution_authorized"] is True'],
 ["sole.parent",'[p["sha"] for p in commit["parents"]]==[stage]'],
 ["one.file",'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH'],
 ["added",'files[0]["status"]=="added"'],
 ["activation.sha",'files[0]["sha"]==blobsha(raw)'],
 ["run.attempt",'run["run_attempt"]==a["run_attempt"]==1'],
 ["run.number",'run["run_number"]==a["workflow_run_number"]==1'],
 ["run.path",'run["path"]==WORKFLOW_PATH'],
 ["stage.check",'check(content_at(path,stage),pin,"Prepared stage "+path)']
 ]) check("guard."+n,ag.includes(s));
 check("output.path",d.controller.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard14-"+os.environ["GITHUB_RUN_ID"])'));
 check("activation.only.contract",H.equal(i.root_activation.child_changes_exactly,[i.activation_path]));
 check("root.freeze.five",i.root_freeze.exact_assignment_count===5);
 check("root.freeze.no.source.change",i.root_freeze.source_bodies_unchanged===true);
 check("root.freeze.workflow.one",i.root_freeze.workflow_assignments.length===1&&i.root_freeze.workflow_assignments[0].name==="CONTROLLER_PIN");
 return {schema:"P196_GUARD14_BOUNDED_WORKFLOW_PEER_CHECKS_V1",checks:rows.length,findings:rows.filter(x=>!x.pass),rows,
 scope:"Immutable text, exact inverse, bootstrap and activation-linkage review only; no execution or original endpoints."};
}