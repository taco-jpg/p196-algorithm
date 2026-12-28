function exactMetadataDerivative(before, edits, H) {
 let raw=before.raw;const operations=[];
 for(const [old,replacement,label,expected] of edits){
  const count=raw.split(old).length-1;
  if(!count||(expected!==undefined&&count!==expected))throw Error(label+": occurrence count "+count);
  raw=raw.split(old).join(replacement);operations.push({old,replacement,count,label});
 }
 let inverse=raw;
 for(const op of [...operations].reverse()){
  const count=inverse.split(op.replacement).length-1;
  if(count!==op.count)throw Error(op.label+": inverse occurrence count "+count);
  inverse=inverse.split(op.replacement).join(op.old);
 }
 if(inverse!==before.raw)throw Error("Inverse did not recover exact prior bytes");
 const result={raw,pin:H.pinText(raw)};
 return {result,record:{before:before.pin,after:result.pin,operations,operation_count:operations.length,substitution_count:operations.reduce((a,x)=>a+x.count,0),inverse_exact:true,subject_evaluated:false}};
}