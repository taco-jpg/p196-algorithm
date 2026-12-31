function checkPrepare2Workflow(I,H){
 const C=[];function ck(t,l,p){C.push({topic:t,label:l,pass:!!p});}
 const old=I.old,current=I.current,inv=I.inverse,F=I.interface,T=I.template,ctrl=I.controller;
 ck("identity","executed predecessor",H.equal(H.textPin(old),inv.parent));
 ck("identity","current workflow",H.equal(H.textPin(current),inv.current));
 ck("identity","current controller",H.equal(H.textPin(ctrl),F.source));
 ck("identity","interface current workflow",H.equal(H.textPin(current),F.workflow));
 ck("identity","template full identity",H.equal(H.textPin(I.template_raw),F.template));
 ck("inverse","whole old workflow embedded",inv.before===old);
 ck("inverse","whole current workflow embedded",inv.after===current);
 ck("inverse","exact12 operations",inv.operations.length===12);
 let f=old;for(const [i,o]of inv.operations.entries()){
  ck("inverse","forward "+i+" exact before",f.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);
  f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);
 }
 ck("inverse","whole forward",f===current);
 let v=current;for(const [i,o]of [...inv.operations].reverse().entries()){
  ck("inverse","reverse "+i+" exact after",v.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);
  v=v.slice(0,o.offset_utf16)+o.before+v.slice(o.offset_utf16+o.after.length);
 }
 ck("inverse","whole reverse",v===old);
 ck("inverse","only9 path renames",inv.operations.filter(o=>o.label.startsWith("separate_workflow_path_")).length===9);
 for(const o of inv.operations.filter(o=>o.label.startsWith("separate_workflow_path_"))){
  ck("inverse",o.label+" old route",o.before==="root972-copy125-prepare1");
  ck("inverse",o.label+" new route",o.after==="root972-copy125-prepare2");
 }
 const pin=JSON.parse(current.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]);
 ck("bootstrap","full current controller pin",H.equal(pin,F.source));
 ck("bootstrap","template same controller pin",H.equal(T.controller,pin));
 ck("bootstrap","template same workflow pin",H.equal(T.workflow,F.workflow));
 ck("bootstrap","template same authority pin",H.equal(T.authority,F.authority));
 for(const literal of [
 'assert os.environ["GITHUB_REPOSITORY"]==REPO',
 'assert os.environ["GITHUB_EVENT_NAME"]=="push"',
 'assert os.environ["GITHUB_REF"]=="refs/heads/main"',
 'assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
 'assert os.environ["GITHUB_RUN_NUMBER"]=="1"',
 'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',
 'if nxt is not None: nxt.remove_header("Authorization")',
 'raw=response.read(maximum+1)',
 'assert len(raw)<=maximum',
 'act["type"]=="file" and act["encoding"]=="base64"',
 'base64.b64decode("".join(act["content"].split()),validate=True)',
 'assert identity(activation_raw)["git_blob"]==act["sha"]',
 'assert activation["controller"]==CONTROLLER_PIN',
 'doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"',
 'assert identity(raw)==CONTROLLER_PIN',
 ]){
  ck("bootstrap-preserved",literal,current.includes(literal));
  ck("bootstrap-parent",literal,old.includes(literal));
 }
 ck("workflow","only contents/actions read",current.includes("permissions:\n  contents: read\n  actions: read\n"));
 ck("workflow","single activation push path",current.includes("      - "+F.activation_path+"\n")&&(current.match(/^      - research\/.*ACTIVATE.json$/gm)||[]).length===1);
 ck("workflow","first attempt job gate",current.includes("if: github.run_attempt == 1"));
 ck("workflow","no cancellation",current.includes("cancel-in-progress: false"));
 ck("workflow","same runner and timeout",current.includes("runs-on: ubuntu-24.04")&&current.includes("timeout-minutes: 60"));
 ck("workflow","fixed temporary activation",current.includes('root/"root972-copy125-prepare2-ACTIVATE.json"'));
 ck("workflow","fixed temporary controller",current.includes('root/"root972-copy125-prepare2-controller.py"'));
 ck("workflow","only controller python entry",current.includes('python3 "$RUNNER_TEMP/root972-copy125-prepare2-controller.py"'));
 ck("workflow","fixed writable preparation root",current.includes('/workspace/scratch/5c8c105226cc'));
 ck("workflow","always retain evidence",current.includes("if: always()\n        uses: actions/upload-artifact@v4"));
 ck("workflow","fixed artifact run/attempt name",current.includes('p196-root972-copy125-prepare2-\u0024{{ github.run_id }}-\u0024{{ github.run_attempt }}'));
 ck("workflow","fixed run output folder",current.includes('\u0024{{ runner.temp }}/p196-root972-copy125-prepare2-\u0024{{ github.run_id }}/'));
 ck("workflow","missing output is failure",current.includes("if-no-files-found: error"));
 ck("workflow","retention30",current.includes("retention-days: 30"));
 ck("workflow","no checkout step",!current.includes("actions/checkout"));
 for(const token of ["git push","gh api","workflow_dispatch","continue-on-error:","contents: write","actions: write"])ck("workflow-forbidden",token,!current.includes(token));
 ck("interface","disabled status",F.status==="DISABLED_PREPARATION_REQUIRING_DISTINCT_PEER_AND_ROOT_FREEZE");
 ck("interface","five documented freeze fields",F.freezes.length===5);
 ck("interface","only current workflow pin freeze",F.freezes.filter(x=>x.file===F.workflow_path).length===1&&F.freezes.find(x=>x.file===F.workflow_path).assignment==="CONTROLLER_PIN");
 ck("interface","sole added activation path",F.activation.sole_added_path===F.activation_path);
 ck("interface","single parent required",F.activation.stage_single_parent_required===true);
 ck("interface","source/provider/checker/target calls0",F.scope.source_compiler_calls===0&&F.scope.provider_compiler_calls===0&&F.scope.checker_calls===0&&F.scope.target_run_calls===0);
 ck("interface","original33 only",F.scope.original_fixture_tests_reused===33&&F.scope.new_fixture_tests===0);
 ck("interface","one prepare worker",F.scope.prepare_worker_processes===1&&F.limits.concurrent_workers===1);
 ck("interface","prepare900sec6GiB",F.limits.prepare_worker_wall_seconds===900&&F.limits.prepare_worker_cpu_seconds===900&&F.limits.memory_bytes===6442450944);
 ck("template","disabled",T.status==="DISABLED_NOT_AUTHORIZED_TO_RUN"&&T.stage_commit===null&&T.target_execution_authorized===false);
 ck("controller-boundary","exact PACKET path",ctrl.includes('PACKET="'+F.root+'"'));
 ck("controller-boundary","exact WORKFLOW path",ctrl.includes('WORKFLOW="'+F.workflow_path+'"'));
 ck("controller-boundary","same temporary activation",ctrl.includes('Path(os.environ["RUNNER_TEMP"])/"root972-copy125-prepare2-ACTIVATE.json"'));
 ck("controller-boundary","same artifact directory",ctrl.includes('("p196-root972-copy125-prepare2-"+os.environ["GITHUB_RUN_ID"])'));
 ck("controller-boundary","exact activation child",ctrl.includes('need([p["sha"] for p in commit["parents"]]==[stage]'));
 ck("controller-boundary","sole added activation",ctrl.includes('len(commit["files"])==1')&&ctrl.includes('commit["files"][0]["filename"]==PACKET+"/ACTIVATE.json"')&&ctrl.includes('commit["files"][0]["status"]=="added"'));
 ck("controller-boundary","stage workflow identity joined",ctrl.includes('(WORKFLOW,a["workflow"])'));
 ck("controller-boundary","first run exact path",ctrl.includes('run["run_attempt"]==run["run_number"]==1')&&ctrl.includes('run["path"]==WORKFLOW'));
 const main=ctrl.slice(ctrl.indexOf("def main():"));
 ck("controller-boundary","main reuses original33",main.includes("results=reuse_original33(plan,authority)"));
 ck("controller-boundary","main has no fixture suite call",!main.includes("run_suite("));
 ck("controller-boundary","one main preparation call",(main.match(/run_prepare_worker\(/g)||[]).length===1);
 ck("controller-boundary","actual preparation900 timeout",ctrl.includes("process.wait(timeout=900)")&&ctrl.includes("resource.setrlimit(resource.RLIMIT_CPU,(900,900))"));
 return {schema:"P196_PREPARE2_WORKFLOW_SUPPLEMENTARY_PEER_CHECKS_V1",comparisons:C.length,findings:C.filter(x=>!x.pass),checks:C,scope:"workflow/bootstrap delta plus exact controller path and activation boundary joins only",execution:false};
}
