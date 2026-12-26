return function derive(parent, changes, H) {
  let text=parent; const operations=[];
  for(const change of changes) {
    const {old_text,new_text,label}=change;
    if(typeof old_text!=="string"||old_text.length===0||typeof new_text!=="string")throw Error("Nonempty exact replacement required");
    const positions=[];let cursor=0;
    while(true){const at=text.indexOf(old_text,cursor);if(at<0)break;positions.push(at);cursor=at+old_text.length;}
    if(positions.length!==change.expected_count)throw Error("Exact replacement count differs: "+label);
    const before=H.identity(text);let out="",at=0;const output_positions=[];
    for(const start of positions){out+=text.slice(at,start);output_positions.push(out.length);out+=new_text;at=start+old_text.length;}
    out+=text.slice(at);
    operations.push({label,old_text,new_text,count:positions.length,input_positions:positions,output_positions,before,after:H.identity(out)});
    text=out;
  }
  let inverse=text;
  for(const op of [...operations].reverse()){
    for(const start of [...op.output_positions].reverse()){
      if(inverse.slice(start,start+op.new_text.length)!==op.new_text)throw Error("Inverse literal mismatch");
      inverse=inverse.slice(0,start)+op.old_text+inverse.slice(start+op.new_text.length);
    }
    if(H.identity(inverse).sha256!==op.before.sha256)throw Error("Inverse source identity mismatch");
  }
  if(inverse!==parent)throw Error("Original source bytes not restored");
  return {text,derivation:{schema:"p196-exact-source-replacement-derivation-v1",parent:H.identity(parent),source:H.identity(text),operations,operation_count:operations.length,replacement_count:operations.reduce((s,x)=>s+x.count,0),exact_inverse:true}};
};