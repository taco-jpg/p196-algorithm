function validateNative613r1(data,H) {
 const checks=[], ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name)};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), sha=H.sha256, git=t=>H.gitBlobOfText(t,H.utf8);
 const f=data.files,b=data.baseline,p=JSON.parse(f["target_plan.json"]),o=JSON.parse(b["target_plan.json"]),d=JSON.parse(f["control_delta.json"]),base=data.baselineBinding;
 for(const r of d.unchanged_files)ok("literal inherited file "+r.path,f[r.path]===b[r.path]&&sha(f[r.path])===r.sha256&&git(f[r.path])===r.git_blob&&H.utf8(f[r.path]).length===r.bytes);
 ok("README explicit final-byte change",f["README.md"]!==b["README.md"]&&!d.unchanged_files.some(r=>r.path==="README.md")&&d.documentation_changes.some(r=>r.current_file==="README.md"));
 for(const k of d.unchanged_fields)ok("unchanged protection "+k,eq(p[k],o[k]));
 for(const [name,path,part] of [["harness","run_raw_target.py",d.harness],["runtime","restore_runtime36.py",d.runtime_wrapper],["workflow","workflow.yml.txt",d.workflow]]) {
  let t=b[path];
  for(const r of part.replacements){ok(name+" exact original occurrence "+r.from,t.split(r.from).length-1===r.occurrences);t=t.split(r.from).join(r.to)}
  ok(name+" full forward",t===f[path]);for(const r of [...part.replacements].reverse())t=t.split(r.to).join(r.from);
  ok(name+" full inverse",t===b[path]);ok(name+" exact hash pair",sha(b[path])===part.baseline_sha256&&sha(f[path])===part.current_sha256);
 }
 for(const part of [d.plan,d.closure,d.execution_manifest,d.source,...d.documentation_changes]){
  ok(part.current_file+" whole forward",data.applyHunks(b[part.baseline_file],part.hunks,false)===f[part.current_file]);
  ok(part.current_file+" whole inverse",data.applyHunks(f[part.current_file],part.hunks,true)===b[part.baseline_file]);
  ok(part.current_file+" final hash pair",sha(b[part.baseline_file])===part.baseline_sha256&&sha(f[part.current_file])===part.current_sha256);
 }
 ok("only two harness substitutions",d.harness.replacements.length===2);
 ok("runtime wrapper entirely literal",d.runtime_wrapper.replacements.length===0&&f["restore_runtime36.py"]===b["restore_runtime36.py"]);
 ok("seven workflow pin/name substitutions",d.workflow.replacements.length===7);
 ok("actual executed baseline pins",base.candidate_commit==="6f689f9783ebbc7ad9c691aaa32be26331ef563a"&&sha(b["target_plan.json"])===base.execution_pins.plan_sha256&&sha(b["run_raw_target.py"])===base.execution_pins.harness_sha256&&sha(b["restore_runtime36.py"])===base.execution_pins.runtime_wrapper_sha256&&sha(b["controls_manifest.json"])===base.execution_pins.execution_manifest_sha256&&sha(b["workflow.yml.txt"])===base.active_workflow.sha256);
 const core=JSON.parse(f["core612.json"]),cl=JSON.parse(f["accepted10_closure.json"]),oldcl=JSON.parse(b["accepted10_closure.json"]);
 ok("unchanged exact current612 core",f["core612.json"]===b["core612.json"]&&core.accepted_count===612&&core.pairs.length===612&&sha(f["core612.json"])==="c0b5a161352ecbf9a33ccaa29e4648b66707ff2ea89bea75145ea228684b899d");
 ok("all ten complete tuples literal",eq(cl.pairs,oldcl.pairs)&&eq(cl.authority,oldcl.authority)&&cl.pairs.length===10);
 ok("exact accepted ordinals",eq(cl.pairs.map(r=>r.accepted_ordinal),[14,15,16,17,18,19,20,21,22,300]));
 ok("unaccepted retry target deduplicated",!core.pairs.some(r=>r.module===p.target.module));
 const emitted=new Set(),byModule=new Map(core.pairs.map(r=>[r.module,r]));
 for(const r of cl.pairs){const q=core.pairs[r.accepted_ordinal-1];ok("same current accepted tuple "+r.module,q&&q.module===r.module&&q.source_sha256===r.source_sha256&&q.object_sha256===r.object_sha256&&eq(q.imports,r.imports)&&!emitted.has(r.module)&&r.imports.filter(x=>x.startsWith("P196.")).every(x=>emitted.has(x)));emitted.add(r.module)}
 const reachable=new Set();function visit(m){if(!m.startsWith("P196.")||reachable.has(m))return;ok("accepted reachable module "+m,byModule.has(m));reachable.add(m);for(const ch of byModule.get(m).imports)visit(ch)}
 for(const m of p.target.direct_imports)visit(m);
 ok("exact full ten-input closure",reachable.size===10&&[...reachable].every(x=>emitted.has(x)));
 ok("accepted612 local-control target excluded",core.pairs[611].module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyTwoSeventeenLocalControl"&&!emitted.has(core.pairs[611].module)&&p.target.module!==core.pairs[611].module);
 ok("closure and core plan pins",p.authority.accepted_pairs===10&&p.authority.maximum_ordinal===300&&p.authority.core_sha256===sha(f["core612.json"])&&p.authority.closure_sha256===sha(f["accepted10_closure.json"])&&p.authority.closure_git_blob===git(f["accepted10_closure.json"]));
 const src=f[p.target.source_file],sp=JSON.parse(f[p.target.source_review.path]);
 ok("exact final428b source",sha(src)==="428b51eccb50cb2406addd28f1c847c8af077a13e84293da1031b1829d37957e"&&sha(src)===p.target.source_sha256&&git(src)===p.target.source_git_blob&&H.utf8(src).length===13843&&p.target.source_bytes===13843);
 const imports=[...src.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(m=>m[1]);
 ok("direct imports unchanged",eq(imports,p.target.direct_imports)&&eq(imports,o.target.direct_imports));
 const audits=[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>"UniformCapLeftTailDynamics.PhaseFiftyTwoSeventeenPrefixRaw."+m[1]);
 ok("same eight actual audit names",audits.length===8&&eq(audits,p.target.expected_audits)&&eq(audits,o.target.expected_audits));
 ok("full85-check repair peer adopted",sha(f[p.target.source_review.path])===p.target.source_review.sha256&&sp.subject.sha256===p.target.source_sha256&&sp.checks.count===85&&sp.checks.failed===0&&sp.scope.complete_headers_unchanged===8&&sp.scope.complete_changed_bodies===3&&sp.native.corrected_source==="UNEXECUTED");
 ok("prior static review correction preserved",f["history/native613_prior_review_correction.json"].includes("proof-mechanics")&&sp.prior_review_correction.mathematical_statements_changed===false);
 ok("unexecuted76b exact history",sha(f["history/native613_unexecuted76b_source.lean.txt"])==="76b926ff8b51e3ccb861eceee127e166e663da172e9c133a7885beb319444e36"&&sp.preventive_review_correction.status==="UNEXECUTED_HISTORY_NOT_A_NATIVE_FAILURE");
 ok("plan pin in unchanged harness mechanism",f["run_raw_target.py"].includes('PLAN_SHA = "'+sha(f["target_plan.json"])+'"'));
 ok("current612 and copy607 distinct",f["run_raw_target.py"].includes('CORE_SHA = "'+p.authority.core_sha256+'"')&&f["run_raw_target.py"].includes('COPY_CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"'));
 ok("one new build only",(f["run_raw_target.py"].match(/builder\.build\(target\["module"\]\)/g)||[]).length===1&&p.builder.invocation_count===1&&p.acceptance.recompile_accepted===false&&p.acceptance.replay_accepted===false);
 const man=JSON.parse(f["controls_manifest.json"]);
 for(const r of man.files)ok("exact execution input "+r.path,sha(f[r.path])===r.sha256&&git(f[r.path])===r.git_blob&&H.utf8(f[r.path]).length===r.bytes);
 ok("unchanged Python AST set",eq(man.python_asts,JSON.parse(b["controls_manifest.json"]).python_asts));
 const wf=f["workflow.yml.txt"];
 ok("manifest pinned in workflow",wf.includes("--manifest-sha "+sha(f["controls_manifest.json"])));
 ok("fresh guarded retry original",wf.split(p.activation_branch).length-1===2&&wf.includes("github.run_attempt == 1")&&wf.includes("cancel-in-progress: false")&&p.activation_branch==="ci/ffba-u17-prefix-r1-428b-20261223");
 ok("exact actual sparse checkout pair",wf.includes(data.prefix)&&wf.split("native611-retained-byte-transport-20261223").length-1===3);
 ok("always-run original retention",wf.includes("if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90"));
 ok("unchanged action pins",f["action_pins.json"]===b["action_pins.json"]);
 ok("fresh retry work paths",Object.values(p.paths).filter(x=>typeof x==="string"&&x.startsWith("p196_")).every(x=>x.startsWith("p196_native613r1_")&&wf.includes(x)));
 const inv=JSON.parse(f["inherited_workflow_inventory.json"]),oldinv=JSON.parse(b["inherited_workflow_inventory.json"]);
 ok("all53 current inherited workflow identities",inv.files.length===53&&eq(inv.files,data.workflowRows)&&inv.new_active_workflows_in_this_preparation===0);
 ok("all52 older workflows unchanged",oldinv.files.length===52&&oldinv.files.every(r=>inv.files.some(x=>eq(x,r))));
 ok("actual failed613 workflow preserved",inv.files.some(r=>r.path===base.active_workflow.path&&r.git_blob===git(b["workflow.yml.txt"])&&r.bytes===H.utf8(b["workflow.yml.txt"]).length));
 const cp=JSON.parse(f["copy227_attachment.json"]);
 ok("exact unchanged provider cardinality",cp.files.length===19&&cp.total_bytes===949584&&data.copyRows.length===19&&cp.new_pairs===0);
 for(const r of cp.files){const q=data.copyRows.find(x=>x.path===r.path),s=data.copyFiles[r.path];ok("exact current provider member "+r.path,q&&q.git_blob===r.git_blob&&q.bytes===r.bytes&&sha(s)===r.sha256&&git(s)===r.git_blob&&H.utf8(s).length===r.bytes)}
 const spec=JSON.parse(data.copyFiles["copy227_spec.json"]);
 for(const r of cl.pairs){const q=spec.pairs.find(x=>x.module===r.module);ok("ten inputs already selected "+r.module,q&&q.source_sha256===r.source_sha256&&q.object_sha256===r.object_sha256&&eq(q.imports,r.imports))}
 ok("provider authority unchanged",p.copy_input.selected_pairs===227&&cp.historical_core_sha256===p.reuse_history.historical_copy_provider_core_sha256&&man.copy_input_manifest_sha256===JSON.parse(b["controls_manifest.json"]).copy_input_manifest_sha256);
 const intake=JSON.parse(f["history/native613_original_intake.json"]);
 ok("actual original failure preserved",intake.original.run===51955127098&&intake.original.job===160635611580&&intake.original.head===base.candidate_commit&&intake.compile.exit_code===1&&intake.checker==="UNSTARTED"&&intake.accepted_before===612&&intake.accepted_after===612);
 ok("exact saved failure intake hash",sha(f["history/native613_original_intake.json"])==="6b866665a917027b8d1224a0147837fcc1347c1ca06e48cd7ed6240fff9861f4");
 ok("genuine612 acceptance literal",f["adopted_authority/native612_acceptance.json"]===b["adopted_authority/native612_acceptance.json"]&&sha(f["adopted_authority/native612_acceptance.json"])===p.authority.original612r1_acceptance_sha256);
 for(const [k,v]of Object.entries(data.historyMapping))ok("whole baseline history "+k,f["history/native613_"+v]===b[k]);
 const status=JSON.parse(f["author_status.json"]);
 ok("inactive sole Root ownership",status.native_owner==="Root"&&status.current_source_native===false&&status.new_active_workflow_added===false&&status.current_accepted_count===612);
 return {schema:"p196-native613r1-final-byte-control-delta-validation/v1",status:"PASS",check_count:checks.length,checks,execution:{native:0,python_import:0,python_ast_execution:0,accepted_rebuild:0,accepted_replay:0,payload:0,original_job_log_endpoint:0,ref:0,workflow_activation:0}};
}
