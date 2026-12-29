function build238r2Executables(F,S,H){
const C={packet:"research/checkpoints/twelve-middle-successor-core-hosted238-repair02",workflow:".github/workflows/p196-twelve-middle-successor-repair02-core.yml",rootdir:"p196-twelve-middle-successor-repair02-core-hosted",result_schema:"p196-twelve-middle-successor-native238repair02-result-v1",pass_status:"PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR02_CORE",grant_status:"ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_REPAIR02_CORE_ACCEPTED_OBJECTS_ONLY"},clone=x=>JSON.parse(JSON.stringify(x));
const oldT=JSON.parse(F["INPUT_BINDINGS.json"]).ordered_targets,T=clone(oldT),t=T[0],p=H.fingerprint(S.source);
Object.assign(t,{source_origin_handoff:H.fingerprint(S.source_descriptor).git_blob_sha1,source_review_blob:H.fingerprint(S.peer).git_blob_sha1,source_review_scope:"Genuine Root final49 current comparisons/8 assessments bind the unchanged repair02 source and complete5510-byte original failure. Two private unused binders renamed and one Nat-only wrapper helper applied positionally. Prior Root120/15 and Uniform254/22 retained without rerun. Full18/17 and4+4 unchanged. SOURCE_ONLY; current controls review and fresh Root797 authority required.",source_pin:[p.bytes,p.sha256],source_git_sha1:p.git_blob_sha1,source_review_publication:"6586c72c112322c4d3679f2e430d2ca5767824c8",source_review_path:"research/checkpoints/twelve-middle-successor-source238-repair02/independent_final_review/ROOT_SOURCE_REVIEW.json",source_review_publication_status:"GENUINE_FINAL_ROOT49_8_WITH_COMPLETE_ORIGINAL_FAILURE_NATIVE_PENDING",prior_repair01_source_review_blob:oldT[0].source_review_blob,prior_repair01_source_review_publication:oldT[0].source_review_publication});
let runner=F["HOSTED_RUNNER.py"],workflow=F["HOSTED_WORKFLOW.yml.txt"],runner_groups=[],workflow_groups=[];
const replace=(kind,label,before,after,count=1)=>{let raw=kind==="runner"?runner:workflow;if(raw.split(before).length-1!==count)throw Error(label+" occurrence");raw=raw.split(before).join(after);(kind==="runner"?runner_groups:workflow_groups).push({label,before,after,count});if(kind==="runner")runner=raw;else workflow=raw;};
replace("runner","repair02 scope docstring",runner.split("\n")[1],runner.split("\n")[1].replace("Sole238repair01","Sole238repair02"));
replace("runner","fresh operative packet",'PACKET = "research/checkpoints/twelve-middle-successor-core-hosted238-repair01"','PACKET = "'+C.packet+'"');
replace("runner","current source and final genuine provenance","TARGETS = "+JSON.stringify(oldT),"TARGETS = "+JSON.stringify(T));
for(const[label,before,after]of [["report schema","p196-twelve-middle-successor-native238repair01-result-v1",C.result_schema],["success label","PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE",C.pass_status],["fresh grant label","ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY",C.grant_status]])replace("runner",label,'"'+before+'"','"'+after+'"');
const oldR=H.fingerprint(F["HOSTED_RUNNER.py"]),newR=H.fingerprint(runner);
for(const[label,before,after,count]of [
["display name","name: P196 sole twelve middle successor repair01 with admitted228 reuse","name: P196 sole twelve middle successor repair02 with admitted228 reuse",1],
["fresh packet activation and fetch root","research/checkpoints/twelve-middle-successor-core-hosted238-repair01",C.packet,2],
["fresh concurrency","p196-twelve-middle-successor-repair01-core-single-root-custody","p196-twelve-middle-successor-repair02-core-single-root-custody",1],
["repair02 step label","Verify the exact activated runner and the sole repaired twelve middle successor core","Verify the exact activated runner and the sole repair02 twelve middle successor core",1],
["fresh owned output root","p196-twelve-middle-successor-repair01-core-hosted",C.rootdir,2],
["exact repair02 runner hash",oldR.sha256,newR.sha256,2],
["workflow self-binding",".github/workflows/p196-twelve-middle-successor-repair01-core.yml",C.workflow,1],
["fresh mandatory artifact","p196-twelve-middle-successor-repair01-core-native-","p196-twelve-middle-successor-repair02-core-native-",1]])replace("workflow",label,before,after,count);
return{C,targets:T,runner,workflow,runner_groups,workflow_groups};
}
