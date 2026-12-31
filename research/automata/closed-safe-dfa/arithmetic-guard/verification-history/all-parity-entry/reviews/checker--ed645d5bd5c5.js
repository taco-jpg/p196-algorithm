function checkGuard11Workflow(H,I){
 const out=[];const check=(name,pass)=>out.push({name,pass:!!pass});const same=(name,a,b)=>check(name,H.equal(a,b));
 const inv=I.inverse,w=I.workflow,p=I.parent,c=I.controller,f=I.interface,t=I.template;
 same("whole parent workflow",inv.before_source,p);same("whole current workflow",inv.after_source,w);
 same("parent workflow pin",H.textPin(p),inv.before);same("current workflow pin",H.textPin(w),inv.after);
 same("interface workflow pin",f.workflow,H.textPin(w));same("interface controller pin",f.controller,H.textPin(c));
 same("exact twelve substitutions",inv.edits.length,12);same("declared substitutions",inv.operation_count,12);
 let a=p;for(let k=0;k<inv.edits.length;k++){const e=inv.edits[k],i=e.before_start_utf16;same("forward exact old region "+k,a.slice(i,i+e.before.length),e.before);a=a.slice(0,i)+e.after+a.slice(i+e.before.length);}
 same("whole forward result",a,w);
 let b=w;for(let k=inv.edits.length-1;k>=0;k--){const e=inv.edits[k],i=e.after_start_utf16;same("reverse exact new region "+k,b.slice(i,i+e.after.length),e.after);b=b.slice(0,i)+e.before+b.slice(i+e.after.length);}
 same("whole inverse result",b,p);
 const literalPin=JSON.parse(w.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]);same("bootstrap current controller pin",literalPin,f.controller);
 same("controller authority binding",JSON.parse(c.match(/^AUTHORITY_PIN=(\{[^\n]+\})/m)[1]),f.authority);
 same("controller manifest binding",JSON.parse(c.match(/^MANIFEST_PIN=(\{[^\n]+\})/m)[1]),f.manifest);
 same("workflow activation path",w.match(/ACTIVATION_PATH="([^"]+)"/)[1],f.activation_path);
 const root=c.match(/^CHECKPOINT_ROOT="([^"]+)"/m)[1];same("controller checkpoint root",root,f.checkpoint_root);
 same("controller activation path",root+"/ACTIVATE.json",f.activation_path);
 same("controller workflow path",c.match(/^WORKFLOW_PATH="([^"]+)"/m)[1],f.workflow_path);
 same("controller task",c.match(/^TASK="([^"]+)"/m)[1],f.task);
 same("disabled author status",c.match(/^PLAN_STATUS="([^"]+)"/m)[1],"DISABLED_PENDING_ROOT_FREEZE");
 for(const key of ["controller","authority","manifest","selection","workflow"])same("template "+key,t[key],f[key]);
 same("template disabled",t.status,"DISABLED_TEMPLATE_NOT_AN_ACTIVATION");
 same("template task",t.task,f.task);same("template requires Root stage",t.stage_commit,"ROOT_STAGE_COMMIT_REQUIRED");same("template no retry",t.automatic_retry_allowed,false);
 same("interface template full pin",f.activation_template,I.pins.template);same("activation template full pin",f.root_activation.activation_template,I.pins.template);
 same("interface exact one-path child",f.root_activation.child_changes_exactly,[f.activation_path]);
 same("interface first attempt",f.root_activation.run_attempt,1);same("interface first run",f.root_activation.run_number,1);same("interface no retry",f.root_activation.automatic_retry_allowed,false);
 const preserved=[
 ['main push trigger','on:\n  push:\n    branches: [main]'],['read-only permissions','permissions:\n  contents: read\n  actions: read'],['no cancellation','cancel-in-progress: false'],['first attempt only','if: github.run_attempt == 1'],['runner version','runs-on: ubuntu-24.04'],['workflow timeout','timeout-minutes: 360'],['repository identity','assert os.environ["GITHUB_REPOSITORY"]==REPO'],['push identity','assert os.environ["GITHUB_EVENT_NAME"]=="push"'],['main ref identity','assert os.environ["GITHUB_REF"]=="refs/heads/main"'],['attempt identity','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"'],['HTTPS redirects only','if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")'],['redirect authorization removal','if nxt is not None: nxt.remove_header("Authorization")'],['bounded request timeout','opener.open(req,timeout=60)'],['bounded response read','raw=response.read(maximum+1)'],['response byte cap','assert len(raw)<=maximum'],['activation exact head reference','"?ref="+os.environ["GITHUB_SHA"]'],['activation validated base64','activation_raw=base64.b64decode("".join(act["content"].split()),validate=True)'],['activation Git identity','assert identity(activation_raw)["git_blob"]==act["sha"]'],['activation controller equality','assert activation["controller"]==CONTROLLER_PIN'],['controller exact Git locator','doc=get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)'],['controller complete identity','assert identity(raw)==CONTROLLER_PIN'],['fixed temporary root','root=pathlib.Path(os.environ["RUNNER_TEMP"])'],['always preserve evidence','if: always()'],['artifact uploader version','uses: actions/upload-artifact@v4'],['missing evidence is error','if-no-files-found: error'],['evidence retention','retention-days: 30']];
 for(const [name,line]of preserved){check("current "+name,w.includes(line));check("inherited "+name,p.includes(line));}
 check("activation downloaded before controller",w.indexOf('act=get(')<w.indexOf('doc=get('));
 check("controller pin before local execution",w.indexOf("assert identity(raw)==CONTROLLER_PIN")<w.indexOf('run: python3 "$RUNNER_TEMP/original-guard11-controller.py"'));
 check("two bounded JSON reads",w.includes('act=get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)'));
 check("fixed activation filename",w.includes('(root/"original-guard11-ACTIVATE.json").write_bytes(activation_raw)'));check("fixed controller filename",w.includes('(root/"original-guard11-controller.py").write_bytes(raw)'));
 check("fixed evidence directory",w.includes('path: ${{ runner.temp }}/p196-original-guard11-${{ github.run_id }}/'));
 check("fixed controller output directory",c.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard11-"+os.environ["GITHUB_RUN_ID"])'));
 check("fixed artifact name",w.includes('name: p196-root494839-original-guard11-${{ github.run_id }}-${{ github.run_attempt }}'));
 check("no checkout or dispatch trigger",!w.includes("actions/checkout")&&!w.includes("workflow_dispatch")&&!w.includes("pull_request:"));
 check("no bootstrap write request",!/\b(method\s*=\s*["'](?:POST|PUT|PATCH|DELETE)|curl\s.*-X)/.test(w));
 check("controller fits bounded JSON envelope",Math.ceil(f.controller.bytes/3)*4+4096<1024*1024);
 same("activation guard preserved except generation",I.parentGuard.replaceAll("original-guard10","original-guard11"),I.guard);
 for(const [name,line]of [
 ["frozen plan",'require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],["explicit authority",'a["execution_authorized"] is True'],["exact activation object",'require(activation==expected'],["sole prepared parent",'[p["sha"] for p in commit["parents"]]==[stage]'],["one added activation file",'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH'],["added file status",'files[0]["status"]=="added"'],["exact activation blob",'files[0]["sha"]==blobsha(raw)'],["original workflow path",'run["path"]==WORKFLOW_PATH'],["first actual run and attempt",'run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1'],["stage file verification",'for path,pin in stage_files: check(content_at(path,stage),pin,']
 ])check("narrow controller "+name,I.guard.includes(line));
 same("Root freeze assignment count",f.root_freeze.exact_assignment_count,5);same("Root sole workflow assignment",f.root_freeze.workflow_assignments.length,1);same("Root workflow assignment name",f.root_freeze.workflow_assignments[0].name,"CONTROLLER_PIN");same("Root workflow assignment old pin",f.root_freeze.workflow_assignments[0].before,f.controller);same("Root preserves source bodies",f.root_freeze.source_bodies_unchanged,true);
 return {schema:"P196_GUARD11_BOUNDED_WORKFLOW_CHECKS_V1",comparison_count:out.length,failed_count:out.filter(x=>!x.pass).length,checks:out,workflow_execution:0,controller_execution:0,source_execution:0,original_actions_endpoint_requests:0,ref_actions:0};
}