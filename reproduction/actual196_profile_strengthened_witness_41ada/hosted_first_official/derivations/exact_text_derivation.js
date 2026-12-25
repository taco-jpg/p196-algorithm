function deriveText(parent, edits, hash) {
  let current=parent; const applied=[];
  for(const e of edits) {
    const at=current.indexOf(e.old);
    if(at<0 || current.indexOf(e.old,at+e.old.length)!==-1) throw new Error('Unique exact edit required: '+e.label);
    current=current.slice(0,at)+e.replacement+current.slice(at+e.old.length);
    applied.push({label:e.label,offset:at,old:e.old,replacement:e.replacement});
  }
  let inverse=current;
  for(const e of [...applied].reverse()) {
    if(inverse.slice(e.offset,e.offset+e.replacement.length)!==e.replacement) throw new Error('Inverse span: '+e.label);
    inverse=inverse.slice(0,e.offset)+e.old+inverse.slice(e.offset+e.replacement.length);
  }
  if(inverse!==parent) throw new Error('Exact inverse mismatch');
  return {text:current,derivation:{schema:'p196-exact-sequential-source-derivation-v1',parent:hash(parent),source:hash(current),edits:applied,forward_inverse_exact:true,source_execution:0,proof_calls:0}};
}
