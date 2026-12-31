function checkGuard19Workflow(input,H) {
 const checks=[];const eq=(name,actual,expected=true)=>checks.push({name,pass:H.equal(actual,expected),actual,expected});
 const {texts:T,pins:P}=input;for(const k of Object.keys(P))eq("identity "+k,H.textPin(T[k]),P[k]);
 const w=T.workflow,old=T.parent_workflow,c=T.controller;
 const i=JSON.parse(T.interface),a=JSON.parse(T.authority),t=JSON.parse(T.activation_template),m=JSON.parse(T.manifest);
 const iv=JSON.parse(T.workflow_inverse),v=iv.changes[0];
 eq("one inverse",iv.changes.length,1);eq("before text",v.before.text,old);eq("after text",v.after.text,w);eq("before pin",v.before.pin,P.parent_workflow);eq("after pin",v.after.pin,P.workflow);
 eq("UTF16 convention",v.coordinate_system,"zero_based_UTF16_code_units");
 let f=old;for(const [n,r] of v.regions.entries()){eq("forward region "+n,f.slice(r.start,r.start+r.delete.length),r.delete);f=f.slice(0,r.start)+r.insert+f.slice(r.start+r.delete.length);}eq("forward whole",f,w);
 let b=w;for(let n=v.regions.length-1;n>=0;n--){const r=v.regions[n];eq("reverse region "+n,b.slice(r.start,r.start+r.insert.length),r.insert);b=b.slice(0,r.start)+r.delete+b.slice(r.start+r.insert.length);}eq("reverse whole",b,old);
 const cp=JSON.parse(w.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]),op=JSON.parse(old.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]);
 eq("independent whole derivation",old.replaceAll("guard18","guard19").replace("with83 copied","with58 copied").replace("Copy83 qualified","Copy58 qualified").replace("audit65 new types","audit74 new types").replace(JSON.stringify(op),JSON.stringify(cp)),w);
 eq("bootstrap controller",cp,P.controller);
 for(const k of ["controller","workflow","authority","manifest","activation_template"])eq("interface "+k,i[k],P[k]);
 for(const k of ["controller","authority","manifest","workflow"])eq("template "+k,t[k],P[k]);
 for(const [n,x] of [["template",t],["authority",a],["manifest",m]])eq(n+" selection",x.selection,i.selection);
 eq("authority manifest",a.manifest,P.manifest);
 const val=(n)=>JSON.parse(c.match(new RegExp("^"+n+"=(.+)$","m"))[1]);
 eq("controller authority",val("AUTHORITY_PIN"),P.authority);eq("controller manifest",val("MANIFEST_PIN"),P.manifest);eq("task",val("TASK"),a.task);
 eq("disabled controller",val("PLAN_STATUS"),"DISABLED_PREPARATION");eq("disabled authority",a.status,"DISABLED_PREPARATION");eq("disabled execution",a.execution_authorized,false);eq("disabled template",t.status,"DISABLED_TEMPLATE_NOT_AN_ACTIVATION");eq("no stage",t.stage_commit,null);
 eq("first workflow",a.workflow_run_number,1);eq("first attempt",a.run_attempt,1);
 eq("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});eq("authority limits",a.limits,m.limits);eq("manifest counts",m.counts,i.counts);eq("authority counts",a.counts,i.counts);
 eq("five sources",m.build_order.length,5);eq("source order",m.build_order.map(x=>x.source.git_blob),i.source_order.map(x=>x.source.git_blob));
 eq("source bytes",m.build_order.reduce((s,x)=>s+x.source.bytes,0),68704);eq("audits",m.build_order.reduce((s,x)=>s+x.audits.length,0),52);eq("full types",m.build_order.reduce((s,x)=>s+x.public_type_count,0),74);
 for(const [k,n] of [["restored_qualified_objects",58],["native_qualified_objects",37],["external_original_objects",21],["restored_object_bytes",44989448],["external_new_full_public_type_credit",0],["old_source_or_type_replays",0]])eq(k,m.counts[k],n);
 for(const k of ["old_archive_downloads","old_original_endpoint_requests","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions"])eq(k,a[k],0);
 for(const k of ["automatic_retry_allowed","separate_official_object_checker","dependency_cache_rebuild_authorized"])eq(k,a[k],false);
 eq("no provider source selection",a.dependency_cache_source_ids,[]);
 const ap="research/checkpoints/494839-original-guard19/ACTIVATE.json",wp=".github/workflows/research-494839-original-guard19-once.yml";
 eq("manifest activation",m.activation_path,ap);eq("authority activation",a.activation_path,ap);eq("manifest workflow",m.workflow_path,wp);eq("authority workflow",a.workflow_path,wp);eq("controller workflow",val("WORKFLOW_PATH"),wp);
 const clauses=[
 "branches: [main]\n    paths:\n      - "+ap,"permissions:\n  contents: read\n  actions: read",
 "group: p196-root494839-original-guard19-original1\n  cancel-in-progress: false",
 "if: github.run_attempt == 1","runs-on: ubuntu-24.04","timeout-minutes: 360",
 'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"',
 'assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
 'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")','nxt.remove_header("Authorization")',
 "with opener.open(req,timeout=60) as response:","raw=response.read(maximum+1)\n              assert len(raw)<=maximum",
 'act=get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)',
 'assert identity(activation_raw)["git_blob"]==act["sha"]','assert activation["controller"]==CONTROLLER_PIN',
 'doc=get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)','assert identity(raw)==CONTROLLER_PIN',
 '(root/"original-guard19-ACTIVATE.json").write_bytes(activation_raw)','(root/"original-guard19-controller.py").write_bytes(raw)',
 'run: python3 "$RUNNER_TEMP/original-guard19-controller.py"',"if: always()\n        uses: actions/upload-artifact@v4",
 "if-no-files-found: error","retention-days: 30"
 ];
 for(const [n,s] of clauses.entries())eq("workflow clause "+n,w.includes(s));
 eq("two strict base64 decodes",(w.match(/validate=True/g)||[]).length,2);eq("two bounded GETs",(w.match(/=get\(/g)||[]).length,2);eq("no checkout/dispatch/schedule",/actions\/checkout|workflow_dispatch|schedule:/.test(w),false);
 eq("controller JSON fits cap",4*Math.ceil(cp.bytes/3)+4096<1024*1024);
 const cc=[
 'OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard19-"+os.environ["GITHUB_RUN_ID"])',
 '"original-guard19-ACTIVATE.json").read_bytes()',
 'require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE","Disabled preparation cannot enter")',
 'a["execution_authorized"] is True','activation==expected','[p["sha"] for p in commit["parents"]]==[stage]',
 'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH',
 'files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw)',
 'run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1',
 'run["repository"]["full_name"]==REPO and run["path"]==WORKFLOW_PATH',
 'for path,pin in stage_files: check(content_at(path,stage),pin,"Prepared stage "+path)',
 'a=activation_guard();m=validate_inputs(a)','if folder.is_dir(): emit_cloud_files(folder)','sys.exit(exit_code)'];
 for(const [n,s] of cc.entries())eq("controller bootstrap join "+n,c.includes(s));
 eq("guard before runtime",c.indexOf("a=activation_guard();m=validate_inputs(a)")<c.indexOf("lean=install_runtime(m)",c.indexOf("def main():")));
 return {schema:"P196_GUARD19_BOUNDED_WORKFLOW_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass).length,checks,executed_subjects:0,executed_controllers:0,endpoint_requests:0};
}