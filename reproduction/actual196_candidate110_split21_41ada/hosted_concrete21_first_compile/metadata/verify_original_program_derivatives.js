function deriveConcrete21Programs(states,donors,pinText) {
 const records=[],derivatives=[],spans=[];
 function check(id,pass,details){records.push({id,pass:!!pass,details});}
 for(const [path,item] of Object.entries(states)){
  const donor=donors[path];check(path+"/donor_identity",JSON.stringify(pinText(donor.raw))===JSON.stringify(item.donor_pin),item.donor_pin);
  let source=donor.raw;const edits=[];
  for(let i=0;i<item.operations.length;i++){
   const op=item.operations[i],positions=[];let cursor=0;
   for(;;){let at=source.indexOf(op.from,cursor);if(at<0)break;positions.push(at);cursor=at+op.from.length;}
   check(path+"/forward/"+i,positions.length===op.occurrences,{expected:op.occurrences,actual:positions.length});
   if(positions.length!==op.occurrences)throw Error(path+" forward "+i);
   for(let j=positions.length-1;j>=0;j--)source=source.slice(0,positions[j])+op.to+source.slice(positions[j]+op.from.length);
   edits.push({...op,after_positions:positions.map((at,j)=>at+j*(op.to.length-op.from.length))});
  }
  check(path+"/exact_current_text",source===item.raw,{donor:pinText(donor.raw),current:pinText(item.raw)});
  let inverse=item.raw;
  for(let i=edits.length-1;i>=0;i--){
   const e=edits[i];
   for(let j=e.after_positions.length-1;j>=0;j--){const at=e.after_positions[j],match=inverse.slice(at,at+e.to.length)===e.to;check(path+"/inverse/"+i+"/"+j,match,{offset:at,bytes:e.to.length});if(!match)throw Error(path+" inverse "+i);inverse=inverse.slice(0,at)+e.from+inverse.slice(at+e.to.length);}
  }
  check(path+"/exact_original_text",inverse===donor.raw,{inverse:pinText(inverse),original:donor.pin});
  check(path+"/final_not_provisional",item.provisional===false);
  const top=text=>{const marks=[...text.matchAll(/^def ([A-Za-z_]\w*)\([^\n]*\):/gm)];return marks.map((m,i)=>({name:m[1],text:text.slice(m.index,(marks[i+1]?.index)||text.indexOf("\nif __name__",m.index)>-1?((marks[i+1]?.index)||text.indexOf("\nif __name__",m.index)):text.length)}));};
  if(path.endsWith(".py")){
   const a=top(donor.raw),b=top(item.raw);
   for(const x of a){const y=b.find(z=>z.name===x.name);if(y&&x.text===y.text)spans.push({path,function:x.name,...pinText(x.text),byte_equal:true});}
  }
  derivatives.push({path,donor:donor.pin,current:pinText(item.raw),operations:edits,operation_count:edits.length,substitution_count:edits.reduce((n,e)=>n+e.occurrences,0),exact_forward_inverse:source===item.raw&&inverse===donor.raw,subject_evaluated:false});
 }
 return {schema:"p196-concrete21-exact-program-derivation-v1",status:records.every(x=>x.pass)?"PASS_EXACT_NEW_SOURCE_DERIVATIVES":"BLOCKED",program_count:derivatives.length,changed_program_count:derivatives.filter(x=>x.operation_count).length,operation_count:derivatives.reduce((n,x)=>n+x.operation_count,0),substitution_count:derivatives.reduce((n,x)=>n+x.substitution_count,0),derivatives,unchanged_top_level_spans:spans,checks:records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,old_validators_replayed:0,subject_calls:0,compiler_calls:0,decoder_calls:0};
}
