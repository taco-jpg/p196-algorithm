function makeWorkflow(){
 const ids=load(N+"ids"),base=load(N+"baseline_workflow");let s=base;const groups=[];
 function replace(label,old,now){
  const positions=[];let at=0;while((at=s.indexOf(old,at))>=0){positions.push(at);at+=old.length;}
  if(!positions.length)throw Error("workflow "+label);
  groups.push({label,old_text:old,new_text:now,count:positions.length,old_offsets_utf16:positions});s=s.split(old).join(now);
 }
 replace("current control directory","research/ci/e8_sixth03_carry624_source_prepare02_v1",ids.CI);
 replace("FIRST execution branch and workflow","e8-sixth03-carry624-source-prepare02","e8-phase-nine-fifth-carry624-source-prepare01");
 replace("static inventory exact alias","research/ci/e8_sixth03_carry624_source_prepare01_v1/STATIC_FILES.json",ids.CI+"/STATIC_FILES.json");
 replace("closed input bundle root","research/checkpoints/e8-sixth03-carry624-source-prepare01",ids.CP);
 replace("current source filename","EightBulkPhaseNineSixthProfile.lean","EightBulkPhaseNineFifthPredecessorBound.lean");
 replace("current bundle evidence basenames","SIXTH03_","FIFTH_");
 replace("uncompiled initial draft basename","SIXTH02_FAILED_SOURCE.lean","FIFTH_INITIAL_DRAFT.lean");
 replace("working and artifact identity","e8-sixth03-carry624-source-prepare01",ids.work_root);
 replace("nested source checkout","e8-sixth03-carry624-checkout",ids.checkout);
 replace("new source plan name","sixth03_carry62401_source_pins.json",ids.new_plan.split("/").pop());
 replace("new source evidence folder","evidence/sixth03_carry62401","evidence/"+ids.cohort);
 replace("descriptive lane label","Sixth03","Phase-nine fifth");
 replace("workflow FIRST display version","source preparation 02","source preparation 01");
 replace("outer plan digest",load(N+"pin_"+load(N+"pinned_roles").baseline_outer).sha256,load(N+"new_outer_pin").sha256);
 return {text:s,groups};
}
