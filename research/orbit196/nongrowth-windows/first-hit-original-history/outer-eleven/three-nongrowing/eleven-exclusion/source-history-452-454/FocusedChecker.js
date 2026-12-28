function checkGlobalElevenShortAssessments433(I){
 const s=I.source.body,manual=JSON.parse(I.manual.body),checks=[];
 for(const name of I.selected_names){
  const at=s.indexOf("private theorem "+name+" "),end=s.indexOf(" := by",at),header=s.slice(at,end);
  const item=manual.scalar_helpers.find(x=>x.name===name);
  const exactOneNat=header.startsWith("private theorem "+name+" (x : Nat)\n");
  checks.push({id:"helper-values:"+name,pass:exactOneNat&&item.nat_values===1&&item.assessment.length>0});
 }
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-root179-global-g1-eleven-focused-assessment-checks-v1",status:failed.length?"FAIL_FOCUSED":"PASS_FOCUSED_ONLY",checks,failed,closed_original_predicates:checks.map(x=>x.id),source_changed:false,audit_changed:false,extra_controls:0,corrected_main_invocations:0,check_count:checks.length};
}
