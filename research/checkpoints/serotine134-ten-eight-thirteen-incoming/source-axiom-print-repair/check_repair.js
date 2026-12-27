function checkAxiomPrintRepair(input,H,P) {
  const checks=[];
  const check=(name,pass,details=null)=>checks.push({name,pass:!!pass,details});
  const pin=(actual,want)=>actual.bytes===want.bytes&&actual.sha256===want.sha256&&actual.git_blob===want.git_blob;
  check("historical_source_origin",input.old_origin==="21a0a5cb9fa02a169e95391022072cb879160e7b");
  check("old_source_full_pin",pin(H(input.old_source),input.old_source_pin));
  check("new_source_full_pin",pin(H(input.new_source),input.new_source_pin));
  check("old_audit_full_pin",pin(H(input.old_audit),input.audit_pin));
  check("new_audit_full_pin",pin(H(input.new_audit),input.audit_pin));
  check("entire_audit_unchanged",input.new_audit===input.old_audit);
  check("exact_public_command",input.command==="#print axioms "+input.module+"."+input.endpoint+"\n");
  check("original_source_has_no_print",!input.old_source.includes("#print axioms"));
  check("new_source_has_one_exact_print",input.new_source.split(input.command).length===2&&[...input.new_source.matchAll(/^#print axioms /gm)].length===1);
  check("exact_unique_namespace_boundary",input.old_source.split(input.marker).length===2&&input.new_source.split(input.marker).length===2);
  check("forward_one_frame",input.old_source.replace(input.marker,input.command+input.marker)===input.new_source);
  check("inverse_one_frame",input.new_source.replace(input.command,"")===input.old_source);
  check("command_immediately_precedes_end",input.new_source.endsWith(input.command+input.marker));
  check("exact_133_byte_delta",H(input.new_source).bytes-H(input.old_source).bytes===133&&input.byte_delta===133);
  const oldRegion=input.old_source.slice(0,input.old_source.indexOf(input.marker));
  const newRegion=input.new_source.slice(0,input.new_source.indexOf(input.command));
  check("entire_declaration_region_identical",oldRegion===newRegion);
  const oldDecls=P.declarations(oldRegion),newDecls=P.declarations(newRegion);
  check("exact_23_declarations",oldDecls.length===23&&newDecls.length===23);
  check("exact_22_private_declarations",oldDecls.filter(d=>d.private).length===22&&newDecls.filter(d=>d.private).length===22);
  for(let i=0;i<oldDecls.length;i++){
    const oldD=oldDecls[i],newD=newDecls[i];
    check("declaration_name_"+oldD.name,oldD.name===newD?.name&&oldD.kind===newD?.kind&&oldD.private===newD?.private);
    check("whole_declaration_"+oldD.name,oldD.whole===newD?.whole);
    check("complete_type_"+oldD.name,oldD.raw_type===newD?.raw_type);
    check("proof_body_"+oldD.name,oldD.body===newD?.body);
  }
  const publicOld=oldDecls.find(d=>d.name===input.endpoint),publicNew=newDecls.find(d=>d.name===input.endpoint);
  check("sole_public_endpoint",newDecls.filter(d=>!d.private).length===1&&!publicNew.private);
  check("full_raw_public_type",publicNew.raw_type===input.expected_raw_type&&publicOld.raw_type===input.expected_raw_type);
  check("raw_public_type_pin",pin(H(publicNew.raw_type),input.expected_raw_type_pin));
  check("seven_explicit_callers",JSON.stringify(P.explicitArguments(publicNew.raw_type))===JSON.stringify(input.arguments)&&input.arguments.length===7);
  const examples=P.auditExamples(input.new_audit);
  check("full_one_audit_type",examples.length===1&&examples[0].raw_type===publicNew.raw_type);
  check("literal_audit_application",examples[0].body.trim()===input.module+"."+input.endpoint+" "+input.arguments.join(" "));
  check("audit_exact_print",input.new_audit.split(input.command).length===2);
  check("original_115_static_report_historical",input.old_author_report.checks_passed===115&&input.old_author_report.checks_failed===0);
  check("old_six_file_seal_remains_unfulfilled",input.old_failed_binding_tree==="60b5522d76ccb5a8ce60c7139bb0843a72ace142"&&input.old_failed_binding_attempts.length===3);
  check("root_finding_not_measured_compiler_failure",input.root_finding.measured_lean_failure===false&&input.root_finding.source_proof_failure===false);
  check("no_forbidden_operation",Object.values(input.operations).every(x=>x===0));
  return {schema:"p196-axiom-print-repair-checks-v1",status:checks.every(x=>x.pass)?"STATIC_SOURCE_PRESERVATION_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,operations:input.operations,qualification:"Static exact-text preservation only. No Lean compilation, axiom command execution, proof replay or scalar diagnostic was performed. Historical115 checks are preserved and were not rerun."};
}
