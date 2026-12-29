"use strict";
function verify(input) {
  const checks=[], check=(name,value)=>checks.push({name,pass:Boolean(value)});
  check("module",input.source.includes("namespace "+input.expected_module+"\n"));
  check("private_exact_adapter",input.source.includes("Lean.mkPrivateNameCore supplier (supplier ++ n.getId)"));
  check("whole_original_parent",input.source.includes(input.existing_original_parent));
  check("whole_same_continuation",input.source.includes(input.same_continuation));
  check("no_forbidden_proof_commands",!/(?:^|\s)(?:sorry|admit|axiom|native_decide)(?:\s|$)/m.test(input.source+"\n"+input.audit));
  for(const ep of input.endpoints) {
    const short=ep.name.split(".").pop(),mark="theorem "+short,start=input.source.indexOf(mark),finish=input.source.indexOf(" := by",start);
    check("unique_source:"+short,start>=0&&start===input.source.lastIndexOf(mark));
    check("full_source_type:"+short,input.source.slice(start+mark.length,finish)===ep.raw_type);
    check("full_imported_type:"+short,input.audit.includes("example"+ep.raw_type+" := by"));
    check("full_imported_call:"+short,input.audit.includes("exact "+ep.name+" "+ep.callers.join(" ")+"\n"));
    check("source_axiom_command:"+short,input.source.includes("#print axioms "+ep.name+"\n"));
    check("audit_axiom_command:"+short,input.audit.includes("#print axioms "+ep.name+"\n"));
  }
  check("source_public_count",(input.source.match(/^theorem /gm)||[]).length===4);
  check("imported_full_count",(input.audit.match(/^example\n/gm)||[]).length===4);
  check("caller_count",input.endpoints.reduce((s,e)=>s+e.callers.length,0)===28);
  return {schema:"p196-low-source-check-result-v1",status:"AUTHOR_METADATA_CHECKS_ONLY_NOT_LEAN_ACCEPTANCE",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,native:0};
}
if(typeof module!=="undefined") module.exports={verify};
