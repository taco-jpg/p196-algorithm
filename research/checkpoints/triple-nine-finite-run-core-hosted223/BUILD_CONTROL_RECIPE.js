function buildSole223Controls(baselineFiles,target,hash){
 const old=baselineFiles["HOSTED_RUNNER.py"],workflowOld=baselineFiles["HOSTED_WORKFLOW.yml.txt"];
 const targetRaw=JSON.stringify([target],null,2);
 if(/\b(?:null|true|false)\b/.test(targetRaw.replace(/"(?:[^"\\]|\\.)*"/g,"")))throw Error("Non-Python token in TARGETS");
 const ops=[
  {label:"current223_docstring",before:'"""Sole generic221 core using33 original providers plus Root-admitted208; no provider replay, repository build, ref write, or credential use."""',after:'"""Sole generic223 finite-run core with embedded examples using33 original providers plus Root-admitted208; no provider replay, repository build, ref write, or credential use."""',count:1},
  {label:"dedicated_packet_and_result_schema",before:"fifteen-six-reduction-core",after:"triple-nine-finite-run-core",count:2},
  {label:"dedicated_packet_version223",before:"hosted221",after:"hosted223",count:1},
  {label:"sole223_source_audit_and_complete_query_inventory",before:old.slice(old.indexOf("TARGETS = "),old.indexOf("STANDARD_PINS = ")),after:"TARGETS = "+targetRaw+"\n",count:1},
  {label:"current223_result_and_authority_labels",before:"FIFTEEN_SIX_REDUCTION_CORE",after:"TRIPLE_NINE_FINITE_RUN_CORE",count:2}
 ];
 function apply(s,operations,reverse=false){for(const x of reverse?[...operations].reverse():operations){const a=reverse?x.after:x.before,b=reverse?x.before:x.after;const n=s.split(a).length-1;if(n!==x.count)throw Error("Exact-span count "+x.label+": "+n+" vs "+x.count);s=s.split(a).join(b);}return s;}
 const runner=apply(old,ops);if(apply(runner,ops,true)!==old)throw Error("Runner whole inverse mismatch");
 const rp=hash.fingerprint(runner);
 const wops=[
  {label:"workflow_current_scope_name",before:"name: P196 sole fifteen-six reduction core with admitted parent reuse",after:"name: P196 sole triple-nine finite-run core with admitted parent reuse",count:1},
  {label:"dedicated_workflow_scope_paths",before:"fifteen-six-reduction-core",after:"triple-nine-finite-run-core",count:7},
  {label:"dedicated_workflow_packet_version223",before:"hosted221",after:"hosted223",count:2},
  {label:"workflow_current_step_name",before:"Verify the exact activated runner and the sole fifteen-six core",after:"Verify the exact activated runner and the sole triple-nine finite-run core",count:1},
  {label:"new_runner_sha_two_checks",before:"ac36d0f8a121dc93eeb750a2de67906ba38aa2e42232ff460355e17ff6b0451e",after:rp.sha256,count:2}
 ];
 const workflow=apply(workflowOld,wops);if(apply(workflow,wops,true)!==workflowOld)throw Error("Workflow whole inverse mismatch");
 return {runner,workflow,runner_ops:ops,workflow_ops:wops,runner_pin:rp,workflow_pin:hash.fingerprint(workflow)};
}
