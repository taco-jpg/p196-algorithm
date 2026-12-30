function buildHead13Workflow(load,store,H) {
  const base=load("head13/baseline_workflow_actual"),cfg=load("head13/inputs_template");
  const changes=[
    ["name: Isolated code-one head obstruction source verification","name: Head25 thirteen-cover two-source verification"],
    ["code1-head-core","head25-thirteen-cover-two"],
    ["code1_head_core","head25_thirteen_cover_two"],
    ["run 36 synthetic controller cases","run 37 synthetic controller cases"],
    ['cfg["required_synthetic_tests"] != 36','cfg["required_synthetic_tests"] != 37'],
    ["Exact controller, fixture, restoration, histories and the one code-one head source verified.","Exact controller, fixture, restoration, histories and both Head25 thirteen-cover sources verified."],
    ["Restore55 exact original imports and verify only the code-one head source","Restore57 exact original imports and verify two Head25 thirteen-cover sources"],
    [load("head13/baseline_inputs_actual").pin.sha256,cfg.pin.sha256]
  ];
  let raw=base.raw;const operations=[];
  for(const [before,after]of changes){const count=raw.split(before).length-1;if(count<1)throw Error("Missing workflow literal "+before);raw=raw.split(before).join(after);operations.push({before,after,occurrences:count});}
  let reverted=raw;
  for(const op of [...operations].reverse()){
    if(reverted.split(op.after).length-1!==op.occurrences)throw Error("Workflow inverse occurrence");
    reverted=reverted.split(op.after).join(op.before);
  }
  if(reverted!==base.raw)throw Error("Whole workflow inverse");
  const current={raw,pin:H.pin(raw),status:"PREPARED"};store("head13/workflow_template",current);
  const inverse={schema:"p196-head25-thirteen-cover-two-workflow-whole-inverse-v1",status:"INERT_INPUTS_READY_FALSE",
    baseline:base.pin,current:current.pin,inputs:cfg.pin,operations,
    whole_forward_exact:true,whole_inverse_exact:true,baseline_raw:base.raw,
    unchanged_actions:load("head13/baseline_inputs_actual").value.actions,
    unchanged_limits:load("head13/baseline_inputs_actual").value.limits,
    fixture_count:37,native_subject_count:2,retained_original_count:57};
  const ir=JSON.stringify(inverse,null,2)+"\n";store("head13/workflow_template_inverse",{raw:ir,value:inverse,pin:H.pin(ir),status:"PREPARED"});
  return{workflow:current.pin,inverse:load("head13/workflow_template_inverse").pin,operations:operations.length};
}
