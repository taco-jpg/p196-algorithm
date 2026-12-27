(function(H){
  const clone=x=>JSON.parse(JSON.stringify(x));
  const json=x=>JSON.stringify(x,null,2)+"\n";
  function pinText(path,text){return {path,...H.pinText(text)};}
  function editText(before,specs,label){
    let current=before;const edits=[];
    for(const z of specs){const [name,old,replacement,expected=1]=z;
      if(!old)throw Error("empty old "+name);
      const positions=[];let p=0;
      while((p=current.indexOf(old,p))>=0){positions.push(p);p+=old.length;}
      if(positions.length!==expected)throw Error(label+" "+name+" expected "+expected+" got "+positions.length);
      const next=current.split(old).join(replacement);
      const inversePositions=positions.map((p,i)=>p+i*(replacement.length-old.length));
      edits.push({label:name,before:old,after:replacement,occurrences:expected,positions_before:positions,positions_after:inversePositions});
      current=next;
    }
    let inverse=current;
    for(const e of [...edits].reverse())for(const p of [...e.positions_after].reverse()){
      if(inverse.slice(p,p+e.after.length)!==e.after)throw Error("inverse placement "+e.label);
      inverse=inverse.slice(0,p)+e.before+inverse.slice(p+e.after.length);
    }
    if(inverse!==before)throw Error(label+" whole inverse");
    return {text:current,delta:{schema:"p196.exact-text-edit-groups.v1",label,before:H.pinText(before),after:H.pinText(current),edits,whole_forward_inverse_exact:true,proof_or_helper_calls:0}};
  }
  function pyBlock(s,start,end){const i=s.indexOf(start),j=s.indexOf(end,i+start.length);if(i<0||j<0)throw Error("block "+start);return s.slice(i,j);}
  return {clone,json,pinText,editText,pyBlock};
})
