function verifyFactored6ProgramDerivatives(){
 const d=load("rootFactored6_source_deltas"),c=[];
 function ck(id,p){c.push({id,pass:!!p});store("rootFactored6DerivativeChecks",c);if(!p)throw Error(id);}
 ck("exact_accepted_donor",d.donor_commit==="c3ccb0ff314c99b9886bef7fe8eb8007f15e377c");
 ck("exact_eight_derivatives",d.operations.length===8);
 ck("source_only_no_execution",d.source_only===true&&d.programs_invoked===0&&d.old_validators_replayed===0&&d.decoder_invocations===0&&d.subject_calls===0&&d.original_requests===0);
 for(let i=0;i<d.operations.length;i++){
  const row=d.operations[i],old=load("rootFactored6Program"+i+"_parentRaw"),cur=load("rootFactored6Program"+i+"_currentRaw");
  let f=old;
  for(let j=0;j<row.operations.length;j++){const op=row.operations[j];ck(i+"."+j+".forward_occurrences",f.split(op.from).length-1===op.occurrences);f=f.split(op.from).join(op.to);}
  ck(i+".whole_forward_exact",f===cur);
  let b=cur;
  for(let j=row.operations.length-1;j>=0;j--){const op=row.operations[j];ck(i+"."+j+".inverse_occurrences",b.split(op.to).length-1===op.occurrences);b=b.split(op.to).join(op.from);}
  ck(i+".whole_inverse_exact",b===old);
 }
 const guard=d.operations[0];
 ck("guard_only_current_function_replaced",guard.path==="require_actual_dependencies.py"&&guard.operations.length===1&&guard.operations[0].from.startsWith("\ndef require_dependencies(")&&guard.operations[0].to.startsWith("\ndef require_dependencies("));
 ck("decoder_only_name_scope_replacements",d.operations[2].operations.every(x=>x.from.length===x.to.length&&x.from.length<40));
 return {schema:"p196.root.factored_repair6.exact_program_derivatives.v1",status:"PASS",checks:c,pass:c.length,fail:0,reviewed_commit:"0aff5579af757945433311333c4a9920afdea99e",reviewed_tree:"f309c9b76c7ccd2913aa22b9dcb0339129878845",source_only:true,programs_evaluated:0,old_validators_replayed:0,decoder_invocations:0,original_requests:0,compiler_calls:0,P196:"UNRESOLVED"};
}