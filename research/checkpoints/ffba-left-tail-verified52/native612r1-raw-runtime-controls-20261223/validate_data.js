function validateNative612r1(data,H) {
 const checks=[];const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name)};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sha=H.sha256,git=t=>H.gitBlobOfText(t,H.utf8);
 const f=data.files,b=data.baseline,p=data.plan,o=data.oldPlan,d=data.delta;
 for(const r of d.unchanged_files)ok("unchanged reviewed file "+r.path,f[r.path]===b[r.path]&&sha(f[r.path])===r.sha256&&git(f[r.path])===r.git_blob);
 for(const k of d.unchanged_fields)ok("unchanged protection "+k,eq(p[k],o[k]));
 for(const [name,part]of [["harness",d.harness],["workflow",d.workflow]]){
  const path=name==="harness"?"run_raw_target.py":"workflow.yml.txt";
  let t=b[path];for(const r of part.replacements){ok(name+" exact occurrence "+r.from,t.split(r.from).length-1===r.occurrences);t=t.split(r.from).join(r.to)}
  ok(name+" whole forward",t===f[path]);for(const r of [...part.replacements].reverse())t=t.split(r.to).join(r.from);
  ok(name+" whole inverse",t===b[path]);
 }
 ok("runtime restore byte identical",f["restore_runtime36.py"]===b["restore_runtime36.py"]);
 const apply=data.applyHunks;
 for(const [path,part]of [["target_plan.json",d.plan],["accepted11_closure.json",d.closure]]){
  ok(path+" whole forward",apply(b[path],part.hunks,false)===f[path]);
  ok(path+" whole inverse",apply(f[path],part.hunks,true)===b[path]);
 }
 const cl=JSON.parse(f["accepted11_closure.json"]),oldcl=JSON.parse(b["accepted11_closure.json"]);
 ok("all11 complete ordered tuples unchanged",eq(cl.pairs,oldcl.pairs)&&cl.pairs.length===11);
 ok("closure authority unchanged",eq(cl.authority,oldcl.authority));
 ok("same source module and audit names",cl.subject.module===oldcl.subject.module&&eq(cl.subject.expected_audits,oldcl.subject.expected_audits));
 const core=JSON.parse(f["core611.json"]);
 ok("actual611 authority",core.accepted_count===611&&core.pairs.length===611);
 ok("target not accepted",!core.pairs.some(x=>x.module===p.target.module));
 for(const row of cl.pairs){const r=core.pairs[row.accepted_ordinal-1];ok("exact accepted pair "+row.module,r.module===row.module&&r.source_sha256===row.source_sha256&&r.object_sha256===row.object_sha256&&eq(r.imports,row.imports));}
 const source=f[p.target.source_file];
 ok("current source pin",sha(source)===p.target.source_sha256&&git(source)===p.target.source_git_blob&&H.utf8(source).length===p.target.source_bytes);
 ok("source one-site inverse",source.replace(data.site.new,data.site.old)===data.oldSource);
 ok("four audits unchanged",eq(source.match(/^#print axioms .+$/gm),data.oldSource.match(/^#print axioms .+$/gm)));
 ok("no second target or draft8014",!source.includes("8014")&&p.target.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyTwoSeventeenLocalControl");
 ok("plan actual pin",f["run_raw_target.py"].includes('PLAN_SHA = "'+sha(f["target_plan.json"])+'"'));
 ok("current core pin",p.authority.core_sha256===sha(f["core611.json"]));
 ok("current closure pin",p.authority.closure_sha256===sha(f["accepted11_closure.json"])&&p.authority.closure_git_blob===git(f["accepted11_closure.json"]));
 ok("same historical COPY_CORE_SHA",f["run_raw_target.py"].includes('COPY_CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"'));
 const man=JSON.parse(f["controls_manifest.json"]);for(const r of man.files)ok("execution input "+r.path,sha(f[r.path])===r.sha256&&git(f[r.path])===r.git_blob&&H.utf8(f[r.path]).length===r.bytes);
 ok("unchanged Python AST set",eq(man.python_asts,JSON.parse(b["controls_manifest.json"]).python_asts));
 const wf=f["workflow.yml.txt"];
 ok("workflow exact manifest pin",wf.includes("--manifest-sha "+sha(f["controls_manifest.json"])));
 ok("new exact guarded branch",wf.split(p.activation_branch).length-1===2&&wf.includes("github.run_attempt == 1"));
 ok("no inherited active workflow edits",data.workflowRows.length===51&&data.oldWorkflowRows.every(r=>data.workflowRows.some(x=>eq(x,r))));
 ok("new inventory member is exact original612 workflow",data.workflowRows.some(r=>r.path===".github/workflows/ffba-u17-local-native612.yml"&&r.git_blob===git(b["workflow.yml.txt"])));
 ok("same provider sibling appears in sparse checkout and execution",wf.split("native611-retained-byte-transport-20261223").length-1===3);
 ok("actual always-run retention",wf.includes("if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90"));
 ok("action pins unchanged",f["action_pins.json"]===b["action_pins.json"]);
 ok("fresh retry paths",Object.values(p.paths).filter(x=>typeof x==="string").filter(x=>x.startsWith("p196_")).every(x=>x.startsWith("p196_native612r1_")));
 for(const r of data.copyRows)ok("unchanged copy227 current sibling "+r.path,sha(data.copyFiles[r.path])===r.sha256&&git(data.copyFiles[r.path])===r.git_blob);
 ok("nineteen provider files",data.copyRows.length===19);
 const fail=JSON.parse(f["history/native612_original_intake.json"]);
 ok("failed original remains unaccepted",fail.status==="COMPILE_FAILED_NO_ACCEPTANCE"&&fail.checker_status==="UNSTARTED"&&fail.accepted_count_unchanged===611);
 ok("repair peer explicitly corrects prior assumption",JSON.parse(f["adopted_peers/local_control_bounds_repair_env_peer.json"]).adopted_full_peer.elaboration_assumption_corrected===true);
 ok("no new Python source or verification mechanism",d.harness.replacements.length===2&&d.runtime_wrapper.byte_identical&&d.workflow.replacements.length===7);
 return {schema:"native612r1_actual_delta_validation_v1",status:"PASS",check_count:checks.length,checks,execution:{native:0,python_import:0,accepted_rebuild:0,accepted_replay:0,payload:0,original_job_log_endpoint:0,ref:0,workflow_activation:0}};
}
