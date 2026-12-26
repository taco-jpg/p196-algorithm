function verifyAuditBinderRepair(input) {
  const checks=[];
  const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
  const line="  intro t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n";
  check("old_redundant_intro_exactly_once",input.auditBefore.split(line).length===2);
  check("single_line_forward_inverse",input.auditAfter===input.auditBefore.replace(line,"") && input.auditAfter.replace(" := by\n"," := by\n"+line)===input.auditBefore);
  check("source_complete_bytes_unchanged",input.sourceBefore===input.sourceAfter);
  const take=s=>s.slice(s.indexOf("example")+7,s.indexOf(" := by"));
  check("complete_literal_audit_type_unchanged",take(input.auditBefore)===take(input.auditAfter));
  check("current_audit_no_redundant_intro",!input.auditAfter.includes(line));
  check("current_audit_exact_application",input.auditAfter.includes(" := by\n  exact "+input.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n"));
  check("axiom_print_unchanged",input.auditBefore.slice(input.auditBefore.indexOf("#print axioms"))===input.auditAfter.slice(input.auditAfter.indexOf("#print axioms")));
  for(const k of ["public_telescope","complete_source_type","complete_literal_audit_type","retained_source_type","retained_literal_type","new_conditional"])
    check("public_type_field:"+k,JSON.stringify(input.typesBefore[k])===JSON.stringify(input.typesAfter[k]));
  check("original_binders_17",input.typesAfter.original_binders===17);
  check("original_premises_14",input.typesAfter.original_premises===14);
  check("five_conclusion_implications",input.typesAfter.conclusion_implications===5);
  check("no_new_premises",input.typesAfter.new_premises===0);
  check("audit_identity_binding",JSON.stringify(input.typesAfter.audit)===JSON.stringify({...input.typesBefore.audit,...input.auditIdentity}));
  const changed=new Set(input.changedPaths);
  for(const old of input.rowsBefore){
    const current=input.rowsAfter.find(r=>r.path===old.path);
    check("path_preserved:"+old.path,!!current);
    if(!changed.has(old.path))check("unchanged_identity:"+old.path,current && old.bytes===current.bytes && old.sha256===current.sha256 && old.git_blob_sha1===current.git_blob_sha1 && old.mode===current.mode);
  }
  check("no_proof_execution",input.execution.Lean===0&&input.execution.models===0&&input.execution.native===0&&input.execution.controllers===0&&input.execution.original_provider===0&&input.execution.refs===0);
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FAILED_DATA_ONLY",check_count:checks.length,checks,qualification:"Author static string/JSON/identity checks only. No Lean execution, source acceptance, or independent review is asserted."};
}
