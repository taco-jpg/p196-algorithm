function exactTextDerivative(original, changes, hash) {
 let value=original; const edits=[];
 for(const item of changes){
   const [label,before,after,expected]=item;
   const positions=[];for(let i=0;;){const p=value.indexOf(before,i);if(p<0)break;positions.push(p);i=p+before.length;}
   if(!positions.length||(expected!==undefined&&positions.length!==expected))throw Error(label+": occurrence mismatch "+positions.length);
   const prior=value;value=value.split(before).join(after);
   edits.push({label,before,after,occurrences:positions.length,positions,result_positions:positions.map((p,i)=>p+i*(after.length-before.length)),before_sha256:hash(prior),after_sha256:hash(value)});
 }
 let restored=value;
 for(const e of [...edits].reverse())for(const p of [...e.result_positions].reverse()){if(restored.slice(p,p+e.after.length)!==e.after)throw Error("Inverse substring "+e.label);restored=restored.slice(0,p)+e.before+restored.slice(p+e.after.length);}
 if(restored!==original)throw Error("Exact inverse failed");
 return {source:value,derivation:{schema:"p196-rank-exactness-hosted-exact-source-derivation-v1",parent_sha256:hash(original),output_sha256:hash(value),operation_count:edits.length,edits,exact_forward:true,exact_inverse:true,source_program_calls:0,AST_calls:0}};
}
