function checkRT8ExpectationCorrection(I){
 const get=r=>I.pool[I.roles[r]].body;
 const M=JSON.parse(get("operand_map")),S=get("source"),A=get("audit");
 const parse=Function(get("declaration_parser")+";return declaration;")();
 const terms=Function(get("argument_parser")+";return splitArgs;")();
 const D=parse(S,I.endpoint),full=I.parent_module+"."+I.parent_endpoint;
 const p=D.proof.indexOf("have hWhole := "+full),e=D.proof.indexOf("\n  have hRetained",p);
 const actual=terms(D.proof.slice(p+("have hWhole := "+full).length,e));
 const checks=[
 {name:"no caller guard or room",pass:M.new_caller_guard_or_room===0&&!D.header.includes("hGuardT")},
 {name:"all63 parent operands",pass:actual.length===63&&JSON.stringify(actual)===JSON.stringify(D.args)&&JSON.stringify(actual)===JSON.stringify(M.parent_operands.map(x=>x.operand))&&M.parent_operands.every((x,i)=>x.position===i+1&&x.formal===D.args[i])},
 {name:"source and audit axiom query",pass:S.includes("namespace "+I.module+"\n")&&S.includes("#print axioms "+I.endpoint+"\n")&&S.includes("end "+I.module)&&A.includes("#print axioms "+I.module+"."+I.endpoint+"\n")}
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r179-433-rt8-focused-expectation-correction-v1",status:failed.length?"FAIL_FOCUSED_SOURCE_EXPECTATIONS":"PASS_THREE_CORRECTED_SOURCE_EXPECTATIONS",checks,failed,selected:I.selected,original_failed_result:I.original_failed_result,source_audit_changed:false,old_240_passed_comparisons_replayed:false,native:0,check_count:checks.length};
}
