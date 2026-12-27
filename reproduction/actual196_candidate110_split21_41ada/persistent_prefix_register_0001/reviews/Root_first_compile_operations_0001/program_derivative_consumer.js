function verifyPersistentDerivations(d,getCurrent,getDonor,describe) {
 const rows=[];const eq=(name,got,want)=>rows.push({name,got,want,pass:JSON.stringify(got)===JSON.stringify(want)});
 eq("program_count",Object.keys(d.programs).length,10);eq("operation_count",d.operations,84);eq("substitution_count",d.substitutions,153);
 let ops=0,subs=0;
 for(const[path,p]of Object.entries(d.programs)){
  const donor=getDonor(path),current=getCurrent(path);eq(path+"/donor_identity",describe(donor),p.donor);eq(path+"/current_identity",describe(current),p.current);
  let candidate=donor;
  for(let i=0;i<p.operations.length;i++){const op=p.operations[i],offsets=[];let j=0;while((j=candidate.indexOf(op.before,j))>=0){offsets.push(j);j+=op.before.length;}
   eq(path+"/op"+i+"/occurrences",offsets.length,op.occurrences);eq(path+"/op"+i+"/offsets",offsets,op.offsets_before);
   eq(path+"/op"+i+"/before_identity",describe(op.before),op.before_identity);eq(path+"/op"+i+"/after_identity",describe(op.after),op.after_identity);
   candidate=candidate.split(op.before).join(op.after);ops++;subs+=offsets.length;
  }
  eq(path+"/complete_current_source",candidate===current,true);eq(path+"/source_not_evaluated",p.source_program_evaluated,false);
 }
 eq("resolved_operations",ops,84);eq("resolved_substitutions",subs,153);
 const failed=rows.filter(r=>!r.pass);
 return{schema:"p196.root.persistent_prefix.independent_program_derivation_review.v1",status:failed.length?"FAIL":"PASS_EXACT_ALL_CURRENT_PROGRAM_DERIVATIONS",passed:rows.length-failed.length,failed:failed.length,rows,old_program_execution:0,old_validators_replayed:0,decoder_evaluations:0,producer_calls:0,compiler_calls:0,proof_calls:0};
}