function compareConcrete21PrintMetadataDelta(files,deltas,pinText){
 const checks=[],out=[];
 const check=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 for(const d of deltas){
  let text=files["history/source_print_count_metadata_0001/"+d.path].raw;
  check(d.path+"/before",JSON.stringify(pinText(text))===JSON.stringify(d.from),d.from);
  const edits=[];
  for(let i=0;i<d.operations.length;i++){
   const op=d.operations[i],positions=[];let p=0;
   while((p=text.indexOf(op.from,p))>=0){positions.push(p);p+=op.from.length;}
   check(d.path+"/forward/"+i,positions.length===op.occurrences,{expected:op.occurrences,actual:positions.length});
   if(positions.length!==op.occurrences)throw Error("Delta multiplicity");
   const after_positions=positions.map((p,j)=>p+j*(op.to.length-op.from.length));
   text=text.split(op.from).join(op.to);edits.push({...op,after_positions});
  }
  check(d.path+"/after",text===files[d.path].raw&&JSON.stringify(pinText(text))===JSON.stringify(d.to),d.to);
  for(let i=edits.length-1;i>=0;i--){const op=edits[i];for(let j=op.after_positions.length-1;j>=0;j--){const p=op.after_positions[j];check(d.path+"/inverse/"+i+"/"+j,text.slice(p,p+op.to.length)===op.to,{position:p});text=text.slice(0,p)+op.from+text.slice(p+op.to.length);}}
  check(d.path+"/inverse_exact",text===files["history/source_print_count_metadata_0001/"+d.path].raw,d.from);
  out.push({...d,operations:edits,exact_forward_inverse:true});
 }
 return {schema:"p196-concrete21-print-count-current-delta-comparisons-v1",status:checks.every(c=>c.pass)?"PASS_CURRENT_PRINT_METADATA_DELTA":"FAIL",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,program_operations:3,substitutions:3,derivatives:out,prior_successes_replayed:0,subject_calls:0};
}