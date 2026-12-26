async function buildCodecsThreeWorkflow(){
 const P=eval("("+load("p196_put_raw_helper")+")"),m=load("codecs_three_metadata"),rt=load("codecs_three_baseline_runtime");
 const old=load("codecs_three_base_workflow.yml_text");let s=old;const edits=[],checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const changes=[
  ["identity","d13-inherited-codecs-remaining","d13-inherited-codecs-final-three"],
  ["package",rt.package,m.package],
  ["caller_digest",rt.artifacts["source_pins_remaining.json"].sha256,m.artifacts["source_pins_remaining.json"].sha256],
  ["report_digest",rt.artifacts["make_report.py"].sha256,m.artifacts["make_report.py"].sha256],
  ["publisher_digest",rt.artifacts["publish_lane.py"].sha256,m.artifacts["publish_lane.py"].sha256],
  ["controller_delta_digest",rt.artifacts["CONTROLLER_DELTA.json"].sha256,m.artifacts["CONTROLLER_DELTA.json"].sha256],
  ["three_target_label","Verify only the four remaining codec sources","Verify only the three remaining codec sources"]
 ];
 for(const[name,before,after]of changes){const count=s.split(before).length-1;ck(name+"_present",count>0);let from=0;for(let i=0;i<count;i++){const at=s.indexOf(before,from);edits.push({name,at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);from=at+after.length;}}
 let f=old;for(const e of edits){ck(e.name+"_forward",f.slice(e.at,e.at+e.before.length)===e.before);f=f.slice(0,e.at)+e.after+f.slice(e.at+e.before.length);}ck("forward_exact",f===s);
 let b=s;for(const e of [...edits].reverse()){ck(e.name+"_inverse",b.slice(e.at,e.at+e.after.length)===e.after);b=b.slice(0,e.at)+e.before+b.slice(e.at+e.after.length);}ck("inverse_exact",b===old);
 ck("only_current_branch",s.includes("branches: ["+m.branch+"]"));ck("no_dispatch",!s.includes("workflow_dispatch"));
 ck("caller_digest_bound",s.includes("pins: '"+m.artifacts["source_pins_remaining.json"].sha256+"'"));
 ck("current_output_exact",s.includes('$RUNNER_TEMP/d13-inherited-codecs-final-three-$P196_LANE'));
 ck("same_cpu_memory_wall_steps",s.includes("ulimit -v 8388608")&&s.includes("timeout-minutes: 155")&&s.includes("timeout-minutes: 165"));
 await P("codecs_three_workflow",s);
 const pin={path:m.package+"/workflow.yml",...load("codecs_three_workflow_identity"),mode:"100644",role:"fresh_branch_only_workflow"};
 m.artifacts["workflow.yml"]=pin;
 const delta={schema:"p196-codecs-final-three-workflow-delta.v1",status:"PASS_UNINVOKED",original:rt.artifacts["workflow.yml"],current:pin,installed_path:".github/workflows/research-d13-inherited-codecs-final-three-ci.yml",edit_groups:edits,edit_count:edits.length,forward_exact:true,inverse_exact:true,checks,native_branch_created:false,activation_guard_created:false};
 await P("codecs_three_workflow_delta",JSON.stringify(delta,null,2)+"\n");
 m.artifacts["WORKFLOW_DELTA.json"]={path:m.package+"/WORKFLOW_DELTA.json",...load("codecs_three_workflow_delta_identity"),mode:"100644",role:"exact_workflow_inverse"};
 store("codecs_three_metadata",m);store("codecs_three_workflow_result",{source:pin,delta:m.artifacts["WORKFLOW_DELTA.json"],checks:checks.length,edit_count:edits.length});
 return load("codecs_three_workflow_result");
}
