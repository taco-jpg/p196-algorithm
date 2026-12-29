function buildSole233Code(B,target,H){
const oldRoot="research/checkpoints/small-four-finite-high-exit-core-hosted231",newRoot="research/checkpoints/small-three-triple-nine-first-exit-core-hosted233";
const oldSlug="p196-small-four-finite-high-exit-core",newSlug="p196-small-three-triple-nine-first-exit-core";
const beforeRunner=B["HOSTED_RUNNER.py"],beforeWorkflow=B["HOSTED_WORKFLOW.yml.txt"],oldTarget=beforeRunner.match(/^TARGETS = .*$/m)[0];
const runnerOperations=[
{id:"01_sole233_docstring",before:'"""Sole generic231 finite-high-exit core with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""',after:'"""Sole generic233 small-three triple-nine first-exit core with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""',count:1},
{id:"02_sole233_packet",before:'PACKET = "'+oldRoot+'"',after:'PACKET = "'+newRoot+'"',count:1},
{id:"03_exact_sole233_target_queries",before:oldTarget,after:"TARGETS = "+JSON.stringify([target]),count:1},
{id:"04_sole233_receipt_schema",before:"p196-small-four-finite-high-exit-native231-result-v1",after:"p196-small-three-triple-nine-first-exit-native233-result-v1",count:1},
{id:"05_sole233_success_scope",before:"PASS_SMALL_FOUR_FINITE_HIGH_EXIT_CORE",after:"PASS_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_CORE",count:1},
{id:"06_sole233_activation_scope",before:"ROOT_APPROVED_SMALL_FOUR_FINITE_HIGH_EXIT_CORE_ACCEPTED_OBJECTS_ONLY",after:"ROOT_APPROVED_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_CORE_ACCEPTED_OBJECTS_ONLY",count:1}];
function transform(body,ops,reverse=false){let out=body;for(const o of reverse?[...ops].reverse():ops){const a=reverse?o.after:o.before,b=reverse?o.before:o.after,n=out.split(a).length-1;if(n!==o.count)throw Error("Exact replacement count "+o.id+" "+n+" expected "+o.count);out=out.split(a).join(b);}return out;}
const runner=transform(beforeRunner,runnerOperations);
if(transform(runner,runnerOperations,true)!==beforeRunner)throw Error("Runner inverse");
const workflowOperations=[
{id:"01_sole233_title",before:"P196 sole small four finite high exit with admitted228 reuse",after:"P196 sole small three triple nine first exit with admitted228 reuse",count:1},
{id:"02_sole233_packet_paths",before:oldRoot,after:newRoot,count:2},
{id:"03_sole233_scope_slug",before:oldSlug,after:newSlug,count:5},
{id:"04_sole233_step_title",before:"Verify the exact activated runner and the sole small four finite high exit core",after:"Verify the exact activated runner and the sole small three triple nine first exit core",count:1},
{id:"05_current_runner_pin",before:H.fingerprint(beforeRunner).sha256,after:H.fingerprint(runner).sha256,count:2}];
const workflow=transform(beforeWorkflow,workflowOperations);
if(transform(workflow,workflowOperations,true)!==beforeWorkflow)throw Error("Workflow inverse");
const oldDelta=JSON.parse(B["EXACT_CONTROLLER_DELTA.json"]);
const compose=(oldOps,newOps)=>oldOps.map(o=>({...o,after:newOps.reduce((s,n)=>s.split(n.before).join(n.after),o.after)}));
const actualRunnerOperations=compose(oldDelta.runner_operations,runnerOperations),actualWorkflowOperations=compose(oldDelta.workflow_operations,workflowOperations);
const originalRunner=B["reference/baseline228r1/HOSTED_RUNNER.py"],originalWorkflow=B["reference/baseline228r1/HOSTED_WORKFLOW.yml.txt"];
if(transform(originalRunner,actualRunnerOperations)!==runner||transform(runner,actualRunnerOperations,true)!==originalRunner)throw Error("Actual228 complete runner inverse");
if(transform(originalWorkflow,actualWorkflowOperations)!==workflow||transform(workflow,actualWorkflowOperations,true)!==originalWorkflow)throw Error("Actual228 complete workflow inverse");
return {runner,workflow,runnerOperations,workflowOperations,actualRunnerOperations,actualWorkflowOperations,root:newRoot,workflow_path:".github/workflows/"+newSlug+".yml",slug:newSlug};
}