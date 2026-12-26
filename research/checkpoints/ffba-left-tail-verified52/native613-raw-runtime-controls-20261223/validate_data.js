function validateNative613(data,H) {
 const checks=[]; const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name)};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sha=H.sha256,git=t=>H.gitBlobOfText(t,H.utf8);
 const f=data.files,b=data.baseline,p=JSON.parse(f["target_plan.json"]),o=JSON.parse(b["target_plan.json"]),d=JSON.parse(f["control_delta.json"]);
 for(const r of d.unchanged_files)ok("inherited identical bytes "+r.path,f[r.path]===b[r.path]&&sha(f[r.path])===r.sha256&&git(f[r.path])===r.git_blob&&H.utf8(f[r.path]).length===r.bytes);
 ok("README is an explicit changed document",!d.unchanged_files.some(r=>r.path==="README.md")&&d.documentation_changes.some(r=>r.current_file==="README.md")&&f["README.md"]!==b["README.md"]);
 for(const k of d.unchanged_fields)ok("unchanged protection "+k,eq(p[k],o[k]));
 for(const [name,path,part]of [["harness","run_raw_target.py",d.harness],["runtime","restore_runtime36.py",d.runtime_wrapper],["workflow","workflow.yml.txt",d.workflow]]){
  let t=b[path];for(const r of part.replacements){ok(name+" exact occurrence "+r.from,t.split(r.from).length-1===r.occurrences);t=t.split(r.from).join(r.to)}
  ok(name+" complete forward",t===f[path]);for(const r of [...part.replacements].reverse())t=t.split(r.to).join(r.from);
  ok(name+" complete inverse",t===b[path]);
  ok(name+" exact before and after pins",sha(b[path])===part.baseline_sha256&&sha(f[path])===part.current_sha256);
 }
 for(const part of [d.plan,d.closure,d.execution_manifest,...d.documentation_changes]){
  ok(part.current_file+" complete hunk forward",data.applyHunks(b[part.baseline_file],part.hunks,false)===f[part.current_file]);
  ok(part.current_file+" complete hunk inverse",data.applyHunks(f[part.current_file],part.hunks,true)===b[part.baseline_file]);
  ok(part.current_file+" actual changed-byte pins",sha(b[part.baseline_file])===part.baseline_sha256&&sha(f[part.current_file])===part.current_sha256);
 }
 const core=JSON.parse(f["core612.json"]),oldCore=JSON.parse(b["core611.json"]),cl=JSON.parse(f["accepted10_closure.json"]);
 ok("current612 authority exact",core.accepted_count===612&&core.pairs.length===612&&sha(f["core612.json"])==="c0b5a161352ecbf9a33ccaa29e4648b66707ff2ea89bea75145ea228684b899d");
 ok("literal611 predecessor catalog preserved",oldCore.accepted_count===611&&eq(core.pairs.slice(0,611),oldCore.pairs));
 ok("accepted612 local control excluded from new target and imports",core.pairs[611].module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyTwoSeventeenLocalControl"&&cl.pairs.every(r=>r.module!==core.pairs[611].module)&&p.target.module!==core.pairs[611].module);
 ok("new raw target absent from accepted catalog",!core.pairs.some(r=>r.module===p.target.module));
 ok("exact ten accepted ordinal identities",eq(cl.pairs.map(r=>r.accepted_ordinal),[14,15,16,17,18,19,20,21,22,300]));
 const emitted=new Set(),byModule=new Map(core.pairs.map(r=>[r.module,r]));
 for(const row of cl.pairs){const q=core.pairs[row.accepted_ordinal-1];ok("exact accepted closure tuple "+row.module,q&&q.module===row.module&&q.source_sha256===row.source_sha256&&q.object_sha256===row.object_sha256&&eq(q.imports,row.imports)&&!emitted.has(row.module)&&row.imports.filter(x=>x.startsWith("P196.")).every(x=>emitted.has(x)));emitted.add(row.module)}
 const reachable=new Set();function visit(m){if(!m.startsWith("P196.")||reachable.has(m))return;ok("accepted reachable module "+m,byModule.has(m));reachable.add(m);for(const k of byModule.get(m).imports)visit(k)}
 for(const m of p.target.direct_imports)visit(m);
 ok("exact full source import closure",reachable.size===emitted.size&&[...reachable].every(x=>emitted.has(x)));
 const acl=JSON.parse(f["history/native613_author_current611_accepted10_closure.json"]);
 ok("author ten full tuples unchanged",eq(acl.pairs,cl.pairs)&&eq(acl.subject,cl.subject));
 ok("current closure and plan authority",cl.authority.accepted_count===612&&p.authority.accepted_pairs===10&&p.authority.maximum_ordinal===300&&p.authority.core_sha256===sha(f["core612.json"])&&p.authority.closure_sha256===sha(f["accepted10_closure.json"])&&p.authority.closure_git_blob===git(f["accepted10_closure.json"]));
 const source=f[p.target.source_file];
 ok("exact fixed new source",sha(source)===p.target.source_sha256&&git(source)===p.target.source_git_blob&&H.utf8(source).length===p.target.source_bytes&&p.target.source_sha256==="a8d91e7ebbe03f7fba6e93cbb8fa49ac198e59904b0702910a3f8582f5af2a2c");
 const imports=[...source.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(m=>m[1]);
 ok("exact two accepted direct imports",eq(imports,p.target.direct_imports));
 const auditNames=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>"UniformCapLeftTailDynamics.PhaseFiftyTwoSeventeenPrefixRaw."+m[1]);
 ok("eight exact actual requested audits",auditNames.length===8&&eq(auditNames,p.target.expected_audits));
 const peer=JSON.parse(f[p.target.source_review.path]);
 ok("complete independent source peer pin",sha(f[p.target.source_review.path])===p.target.source_review.sha256&&peer.subject.source_sha256===p.target.source_sha256&&peer.source_review.full_proof_bodies===8&&peer.validation.all_pass===true);
 ok("plan pin in harness",f["run_raw_target.py"].includes('PLAN_SHA = "'+sha(f["target_plan.json"])+'"'));
 ok("current612 and historical607 pins remain separate",f["run_raw_target.py"].includes('CORE_SHA = "'+p.authority.core_sha256+'"')&&f["run_raw_target.py"].includes('COPY_CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"'));
 ok("single new builder invocation retained",(f["run_raw_target.py"].match(/builder\.build\(target\["module"\]\)/g)||[]).length===1&&p.builder.invocation_count===1&&p.acceptance.recompile_accepted===false&&p.acceptance.replay_accepted===false);
 const man=JSON.parse(f["controls_manifest.json"]);
 for(const r of man.files)ok("current execution input "+r.path,sha(f[r.path])===r.sha256&&git(f[r.path])===r.git_blob&&H.utf8(f[r.path]).length===r.bytes);
 ok("unchanged Python AST set",eq(man.python_asts,JSON.parse(b["controls_manifest.json"]).python_asts));
 const wf=f["workflow.yml.txt"];
 ok("exact execution manifest workflow pin",wf.includes("--manifest-sha "+sha(f["controls_manifest.json"])));
 ok("exact fresh guarded original branch",wf.split(p.activation_branch).length-1===2&&wf.includes("github.run_attempt == 1")&&wf.includes("cancel-in-progress: false"));
 ok("same sparse provider attachment",wf.split("native611-retained-byte-transport-20261223").length-1===3&&p.copy_input.packet_directory==="native611-retained-byte-transport-20261223");
 ok("same always-run retention",wf.includes("if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90"));
 ok("exact action pins unchanged",f["action_pins.json"]===b["action_pins.json"]);
 ok("fresh native613 work paths",Object.values(p.paths).filter(x=>typeof x==="string"&&x.startsWith("p196_")).every(x=>x.startsWith("p196_native613_")));
 const inv=JSON.parse(f["inherited_workflow_inventory.json"]),oldInv=JSON.parse(b["inherited_workflow_inventory.json"]);
 ok("all52 actual inherited workflows",inv.files.length===52&&eq(inv.files,data.workflowRows));
 ok("previous51 workflow identities unchanged",oldInv.files.length===51&&oldInv.files.every(r=>inv.files.some(x=>eq(x,r))));
 ok("additional actual612r1 workflow exact",inv.files.some(r=>r.path===".github/workflows/ffba-u17-local-native612r1.yml"&&r.git_blob===git(b["workflow.yml.txt"])));
 const cp=JSON.parse(f["copy227_attachment.json"]);ok("nineteen exact current sibling files",cp.files.length===19&&cp.total_bytes===949584&&data.copyRows.length===19);
 for(const r of cp.files){const a=data.copyRows.find(x=>x.path===r.path),s=data.copyFiles[r.path];ok("same current copy227 member "+r.path,a&&a.git_blob===r.git_blob&&a.bytes===r.bytes&&sha(s)===r.sha256&&git(s)===r.git_blob&&H.utf8(s).length===r.bytes)}
 const spec=JSON.parse(data.copyFiles["copy227_spec.json"]);for(const r of cl.pairs){const q=spec.pairs.find(x=>x.module===r.module);ok("closure already within copy227 "+r.module,q&&q.source_sha256===r.source_sha256&&q.object_sha256===r.object_sha256&&eq(q.imports,r.imports))}
 ok("no copy provider expansion",p.copy_input.selected_pairs===227&&cp.new_pairs===0&&cp.historical_core_sha256===p.reuse_history.historical_copy_provider_core_sha256);
 const intake=JSON.parse(f["adopted_authority/native612_acceptance.json"]);
 ok("adopt exact genuine612 acceptance metadata",sha(f["adopted_authority/native612_acceptance.json"])===p.authority.original612r1_acceptance_sha256&&intake.accepted_before===611&&intake.accepted_after===612&&intake.original.run===51951332514&&intake.original.head===d.baseline.successful_candidate);
 const corrected=JSON.parse(f["adopted_peers/native612r1_root_control_review.json"]);
 ok("Root baseline documentary correction adopted",corrected.status==="PASS_WITH_DOCUMENTARY_ERRATUM_NO_EXECUTABLE_CHANGE"&&corrected.metadata_erratum.execution_input_changes===0&&d.baseline.original_author137_validation_not_reused===true);
 ok("baseline historical records preserved",f["history/native612r1_control_delta_as_published.json"]===b["control_delta.json"]&&f["history/native612r1_original_author_validation.json"]===b["author_validation.json"]&&f["history/native612r1_README.md"]===b["README.md"]);
 ok("bounded actual control delta only",d.harness.replacements.length===7&&d.runtime_wrapper.replacements.length===1&&d.workflow.replacements.length===7&&d.runtime_wrapper.only_reported_catalog_number_changes===true);
 return {schema:"p196-native613-final-byte-control-delta-validation/v1",status:"PASS",check_count:checks.length,checks,execution:{native:0,python_import:0,python_ast_execution:0,accepted_rebuild:0,accepted_replay:0,payload:0,original_job_log_endpoint:0,ref:0,workflow_activation:0}};
}
