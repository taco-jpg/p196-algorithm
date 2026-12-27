function deriveFinalLabelCutText(raw, path, edits, H) {
 const original=raw,operations=[];
 for(const edit of edits){
  const from=edit.from,to=edit.to;
  if(typeof from!=="string"||!from.length||typeof to!=="string")throw Error("Exact nonempty text edit required");
  if(from===to)continue;
  const count=raw.split(from).length-1;
  if(count===0){if(edit.optional)continue;throw Error("Missing selector in "+path+": "+from);}
  if(edit.count!==undefined&&count!==edit.count)throw Error("Selector cardinality in "+path+": "+from);
  const before=H.pinText(raw),pieces=raw.split(from),offsets=[];let next=pieces[0];
  for(let i=1;i<pieces.length;i++){offsets.push(next.length);next+=to+pieces[i];}
  let inverse=next;
  for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);
  if(inverse!==raw)throw Error("Nonreversible text edit "+path);
  operations.push({from,to,count,result_offsets:offsets,before,after:H.pinText(next)});
  raw=next;
 }
 return{raw,pin:H.pinText(raw),derivation:{path,donor:H.pinText(original),result:H.pinText(raw),operations,exact_forward_and_positional_inverse:true,subject_executed:false}};
}
return deriveFinalLabelCutText;