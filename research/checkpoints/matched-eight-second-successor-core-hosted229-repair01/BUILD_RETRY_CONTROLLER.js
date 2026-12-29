function buildRetryController(baseline, target, H) {
 const runnerOps=[], workflowOps=[];
 function replace(s, before, after, expected, label, ops) {
  const count=s.split(before).length-1;
  if(count!==expected || before===after) throw new Error(label+": expected "+expected+" occurrences, got "+count);
  ops.push({label,before,after,count});return s.split(before).join(after);
 }
 const root="research/checkpoints/matched-eight-second-successor-core-hosted229-repair01";
 const workflowPath=".github/workflows/p196-matched-eight-second-successor-repair01-core-accepted.yml";
 let runner=baseline.runner;
 runner=replace(runner,'"""Sole generic229 matched-eight second successor with exact admitted parent reuse; no provider replay, repository build, ref write, or credential use."""','"""Sole generic229 repair01 with the exact reviewed one-expression source correction and admitted parent reuse; no provider replay, repository build, ref write, or credential use."""',1,"retry documentation",runnerOps);
 runner=replace(runner,'PACKET = "research/checkpoints/matched-eight-second-successor-core-hosted229"','PACKET = "'+root+'"',1,"fresh packet root",runnerOps);
 const start=runner.indexOf("TARGETS = "),end=runner.indexOf("\nSTANDARD_PINS =",start);
 if(start<0||end<0)throw new Error("TARGETS bounds");
 const oldBlock=runner.slice(start,end),newBlock="TARGETS = "+JSON.stringify([target],null,2);
 runner=replace(runner,oldBlock,newBlock,1,"current repaired target and source authority only",runnerOps);
 runner=replace(runner,'"p196-matched-eight-second-successor-core-hosted-native-result-v1"','"p196-matched-eight-second-successor-repair01-core-hosted-native-result-v1"',1,"retry receipt schema",runnerOps);
 runner=replace(runner,'"PASS_MATCHED_EIGHT_SECOND_SUCCESSOR_CORE"','"PASS_MATCHED_EIGHT_SECOND_SUCCESSOR_REPAIR01_CORE"',1,"retry terminal label",runnerOps);
 runner=replace(runner,'"ROOT_APPROVED_MATCHED_EIGHT_SECOND_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"','"ROOT_APPROVED_MATCHED_EIGHT_SECOND_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY"',1,"fresh retry activation label",runnerOps);
 let workflow=baseline.workflow;
 workflow=replace(workflow,"research/checkpoints/matched-eight-second-successor-core-hosted229",root,2,"fresh activation-only packet trigger and environment",workflowOps);
 workflow=replace(workflow,"p196-matched-eight-second-successor-","p196-matched-eight-second-successor-repair01-",5,"fresh concurrency/temp/artifact/workflow names",workflowOps);
 workflow=replace(workflow,"name: P196 sole matched-eight second successor with admitted parent reuse","name: P196 sole matched-eight second successor repair01 with admitted parent reuse",1,"retry workflow title",workflowOps);
 workflow=replace(workflow,"and the sole matched-eight second successor core","and the sole matched-eight second successor repair01 core",1,"retry step title",workflowOps);
 workflow=replace(workflow,H.fingerprint(baseline.runner).sha256,H.fingerprint(runner).sha256,2,"current exact runner pins",workflowOps);
 function inverse(s,ops){for(const op of [...ops].reverse()){if(s.split(op.after).length-1!==op.count)throw new Error("Inverse occurrence "+op.label);s=s.split(op.after).join(op.before);}return s;}
 if(inverse(runner,runnerOps)!==baseline.runner || inverse(workflow,workflowOps)!==baseline.workflow)throw new Error("Whole executable inverse failed");
 return {root,workflowPath,runner,workflow,runner_operations:runnerOps,workflow_operations:workflowOps,whole_inverse:true};
}
