function review229ProvenanceCorrection(before,after,overlay,oldDescriptor,newDescriptor,readback,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),at=(o,p)=>p.reduce((x,k)=>x[k],o),pin=(s,p)=>{const x=H.fingerprint(s);return x.bytes===p.bytes&&x.sha256===p.sha256&&x.git_blob_sha1===p.git_blob_sha1;};
 const check=(name,fn)=>{try{checks.push({name,pass:!!fn()});}catch(e){checks.push({name,pass:false,error:String(e)});}};
 const r=JSON.parse(overlay.files["TRANSPORT_PUBLICATION_CORRECTION.json"]),paths=r.changed_bodies.map(x=>x.path);
 check("only declared six current bodies differ",()=>eq(Object.keys(after).filter(p=>after[p]!==before[p]).sort(),[...paths].sort())&&paths.length===6);
 check("other97 bodies exact",()=>Object.keys(before).filter(p=>!paths.includes(p)).length===97&&Object.keys(before).filter(p=>!paths.includes(p)).every(p=>before[p]===after[p]));
 for(const m of overlay.manifest)check("whole correction member "+m.path,()=>pin(overlay.files[m.path],m));
 for(const m of r.changed_bodies){
  check("exact frozen preimage "+m.path,()=>overlay.files["history/preimage/"+m.path]===before[m.path]&&pin(before[m.path],m.before));
  check("exact corrected body "+m.path,()=>overlay.files["current/"+m.path]===after[m.path]&&pin(after[m.path],m.after));
 }
 function apply(raw,m,reverse){const obj=JSON.parse(raw);for(const op of reverse?[...m.scalar_replacements].reverse():m.scalar_replacements){const par=at(obj,op.path.slice(0,-1)),k=op.path.at(-1),from=reverse?op.after:op.before,to=reverse?op.before:op.after;if(!eq(par[k],from))throw Error("Scalar preimage");par[k]=to;}return JSON.stringify(obj,null,2)+"\n";}
 for(const m of r.json_full_forward_inverse){
  check("whole narrow forward "+m.path,()=>apply(before[m.path],m,false)===after[m.path]);
  check("whole narrow inverse "+m.path,()=>apply(after[m.path],m,true)===before[m.path]);
 }
 const b=r.builder_full_inverse;
 check("builder only named constant changed",()=>before[b.path].split(b.before).length-1===1&&before[b.path].replace(b.before,b.after)===after[b.path]&&after[b.path].replace(b.after,b.before)===before[b.path]);
 for(const p of r.primary_fields)check("correct reviewed transport publication "+p.path,()=>at(JSON.parse(after[p.path]),p.selector)==="b4c01d10969fdb29dc44b62874eb674b1fdd73a7");
 const inp=JSON.parse(after["INPUT_BINDINGS.json"]);
 for(const k of ["activation_template","executed228_baseline"])check("dependent current input pin "+k,()=>pin(after[inp.pin_paths[k]],inp.pins[k]));
 check("current runner and workflow descriptors exact unchanged",()=>eq(newDescriptor.runner,oldDescriptor.runner)&&eq(newDescriptor.workflow,oldDescriptor.workflow)&&after["HOSTED_RUNNER.py"]===before["HOSTED_RUNNER.py"]&&after["HOSTED_WORKFLOW.yml.txt"]===before["HOSTED_WORKFLOW.yml.txt"]);
 check("source audit and provider descriptors unchanged",()=>["source","full_literal_audit","identity52","closed_manifest","closure","genuine_source_peer"].every(k=>eq(newDescriptor[k],oldDescriptor[k])));
 check("source and old author suites not repeated",()=>r.baseline_author_suite_runs===0&&r.source_peer_suite_runs===0&&readback.baseline236_checks_rerun===0&&readback.source158_checks_rerun===0);
 const oldD=JSON.parse(before["EXACT_CONTROLLER_DELTA.json"]),newD=JSON.parse(after["EXACT_CONTROLLER_DELTA.json"]);
 check("all executable inverse operations unchanged",()=>eq(oldD.runner_operations,newD.runner_operations)&&eq(oldD.workflow_operations,newD.workflow_operations));
 check("all prior native receipts remain exact",()=>Object.keys(before).filter(p=>p.endsWith("LEAN_VERIFICATION.redacted.json")).every(p=>before[p]===after[p]));
 check("frozen descriptor and readback retained",()=>pin(overlay.files["history/FROZEN103_DESCRIPTOR.json"],newDescriptor.preserved_frozen_handoff.descriptor)&&pin(overlay.files["history/FROZEN103_READBACK.json"],newDescriptor.preserved_frozen_handoff.readback));
 const a=JSON.parse(after["ACTIVATION.TEMPLATE.json"]);
 check("fresh disabled authority remains unchanged",()=>a.enabled===false&&a.task===null&&a.activation_id===null&&a.current_control_review_pin===null&&inp.authority.operative_ledger===null);
 check("old acf9 bootstrap failure evidence retained",()=>after["failure_bootstrap429/ROOT_BOOTSTRAP_FAILURE.json"]===before["failure_bootstrap429/ROOT_BOOTSTRAP_FAILURE.json"]&&after["failure_bootstrap429/ACTUAL_JOB.log"]===before["failure_bootstrap429/ACTUAL_JOB.log"]);
 return {schema:"p196-root229-independent-provenance-correction-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,baseline245_passing_observations_retained:true,baseline_suite_rerun:0,native:0,provider_replay:0};
}
