function checkWorkflow(x,H){
 const {old,current,workflowInverse:inv,interface:i,template:t,freeze:f,frozen}=x,rows=[];
 const ck=(name,ok)=>rows.push({name,ok:!!ok}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 eq("old.pin",H.textPin(old),inv.parent);eq("new.pin",H.textPin(current),inv.current);
 eq("old.complete",old,inv.complete_before);eq("new.complete",current,inv.complete_after);
 let s=old;
 for(let n=0;n<inv.operations.length;n++){const o=inv.operations[n];eq("edit.before."+n,s.slice(o.at_utf16,o.at_utf16+o.before.length),o.before);s=s.slice(0,o.at_utf16)+o.after+s.slice(o.at_utf16+o.before.length);}
 eq("whole.forward",s,current);
 for(let n=inv.operations.length-1;n>=0;n--){const o=inv.operations[n];eq("edit.after."+n,s.slice(o.at_utf16,o.at_utf16+o.after.length),o.after);s=s.slice(0,o.at_utf16)+o.before+s.slice(o.at_utf16+o.after.length);}
 eq("whole.reverse",s,old);eq("edit.count",inv.operations.length,13);
 const subs=new Map(f.subjects.map(s=>[s.role,s]));
 const auth=subs.get("authority"),ctrl=subs.get("controller"),wf=subs.get("workflow");
 for(const [role,p]of subs){eq("freeze.before.hash."+role,H.textPin(p.before.source_text),p.before.source);eq("freeze.after.hash."+role,H.textPin(p.after.source_text),p.after.source);}
 eq("freeze.workflow.before",wf.before.source_text,current);eq("freeze.workflow.after",wf.after.source_text,frozen);
 eq("interface.workflow",i.workflow,wf.before.source);eq("interface.controller",i.controller,ctrl.before.source);eq("interface.authority",i.authority,auth.before.source);
 const getAssignment=(text,n)=>{const ms=text.split("\n").map(l=>l.trimStart()).filter(l=>l.startsWith(n+"="));if(ms.length!==1)throw Error("Unique "+n);return JSON.parse(ms[0].slice(n.length+1));};
 const oldPin=getAssignment(current,"CONTROLLER_PIN"),newPin=getAssignment(frozen,"CONTROLLER_PIN");
 eq("workflow.controller.before",oldPin,ctrl.before.source);eq("workflow.controller.after",newPin,ctrl.after.source);
 eq("workflow.freeze.single",current.replace(JSON.stringify(oldPin),JSON.stringify(newPin)),frozen);
 eq("template.controller",t.controller,i.controller);eq("template.workflow",t.workflow,i.workflow);eq("template.authority",t.authority,i.authority);
 eq("template.disabled",t.status,"DISABLED_TEMPLATE_NOT_AN_ACTIVATION");eq("template.retry",t.automatic_retry_allowed,false);
 eq("root.interface.fields",i.root_freeze.exact_assignment_count,5);eq("root.actual.fields",f.changes.length,5);
 let c=ctrl.before.source_text;
 for(const ch of f.changes.filter(c=>c.artifact==="controller")){
  eq("controller.before."+ch.assignment,getAssignment(c,ch.assignment),ch.before);
  c=c.replace(new RegExp("^"+ch.assignment+"=.+$","m"),ch.assignment+"="+JSON.stringify(ch.after));
 }
 eq("controller.two.fields.only",c,ctrl.after.source_text);
 eq("controller.authority.link",getAssignment(c,"AUTHORITY_PIN"),auth.after.source);
 const a=JSON.parse(auth.before.source_text),b=JSON.parse(auth.after.source_text);
 a.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";a.execution_authorized=true;
 eq("authority.only.two.fields",a,b);
 const strings=[
 'branches: [main]','permissions:\n  contents: read\n  actions: read',
 'cancel-in-progress: false','if: github.run_attempt == 1','runs-on: ubuntu-24.04','timeout-minutes: 360',
 'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"',
 'assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
 'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',
 'if nxt is not None: nxt.remove_header("Authorization")',
 'with opener.open(req,timeout=60) as response:','raw=response.read(maximum+1)','assert len(raw)<=maximum',
 'act=get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)',
 'assert act["type"]=="file" and act["encoding"]=="base64"',
 'activation_raw=base64.b64decode("".join(act["content"].split()),validate=True)',
 'assert identity(activation_raw)["git_blob"]==act["sha"]',
 'assert activation["controller"]==CONTROLLER_PIN',
 'doc=get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)',
 'assert doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"',
 'raw=base64.b64decode("".join(doc["content"].split()),validate=True)',
 'assert identity(raw)==CONTROLLER_PIN',
 'if: always()','uses: actions/upload-artifact@v4','if-no-files-found: error','retention-days: 30'
 ];
 for(let n=0;n<strings.length;n++){ck("bootstrap.inherited."+n,old.includes(strings[n]));ck("bootstrap.retained."+n,current.includes(strings[n]));}
 const root="research/checkpoints/494839-original-guard10";
 eq("activation.path",i.activation_path,root+"/ACTIVATE.json");
 ck("activation.push.path",current.includes("      - "+i.activation_path+"\n"));
 ck("activation.bootstrap.path",current.includes('ACTIVATION_PATH="'+i.activation_path+'"'));
 eq("activation.only.child",i.root_activation.child_changes_exactly,[i.activation_path]);
 ck("no.dispatch",!current.includes("workflow_dispatch:")&&!current.includes("pull_request:"));
 ck("output.activation.fixed",current.includes('(root/"original-guard10-ACTIVATE.json").write_bytes(activation_raw)'));
 ck("output.controller.fixed",current.includes('(root/"original-guard10-controller.py").write_bytes(raw)'));
 ck("invocation.same.file",current.includes('run: python3 "$RUNNER_TEMP/original-guard10-controller.py"'));
 ck("artifact.fixed",current.includes('path: '+'$'+'{{ runner.temp }}/p196-original-guard10-'+'$'+'{{ github.run_id }}/'));
 ck("artifact.attempt.bound",current.includes('name: p196-root494839-original-guard10-'+'$'+'{{ github.run_id }}-'+'$'+'{{ github.run_attempt }}'));
 ck("controller.output.matches",c.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard10-"+os.environ["GITHUB_RUN_ID"])'));
 ck("controller.path.matches",c.includes('WORKFLOW_PATH="'+i.workflow_path+'"')&&c.includes('CHECKPOINT_ROOT="'+root+'"'));
 eq("fixed.sources",i.counts.new_guard_sources,4);eq("fixed.types",i.counts.new_public_types,29);eq("fixed.audits",i.counts.new_guard_ordered_axioms,21);
 eq("fixed.providers",i.counts.restored_fresh_objects,31);eq("fixed.quarantine",i.counts.quarantined_original_objects,0);
 eq("probe.theorems",i.computational_output.theorem_count,0);eq("probe.case.scope",i.computational_output.cases,56);eq("probe.steps",i.computational_output.further_transitions,60);
 eq("probe.classification",i.computational_output.stdout_role,"BOUNDED_COMPUTATIONAL_EVIDENCE_NOT_KERNEL_THEOREM");
 eq("limits",i.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 return{schema:"P196_GUARD10_WORKFLOW_BOUNDED_STATIC_PEER_V1",comparisons:rows.length,findings:rows.filter(r=>!r.ok),rows,scope:"Workflow/bootstrap and exact frozen linkage only; no controller/helper/source/workflow execution."};
}