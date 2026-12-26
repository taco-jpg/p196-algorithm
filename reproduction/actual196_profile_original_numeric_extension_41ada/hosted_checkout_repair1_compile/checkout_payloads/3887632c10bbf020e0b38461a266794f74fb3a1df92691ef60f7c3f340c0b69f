function(parent,changes,H){
 let out=parent; const operations=[];
 for(const [from,to,expected]of changes){
  const locate=(s,p)=>{let r=[],q=0;while((q=s.indexOf(p,q))!==-1){r.push(q);q+=p.length;}return r;};
  const positions=locate(out,from);if(positions.length!==expected)throw Error("Exact literal count "+from+" "+positions.length+" != "+expected);
  const before=out;out=out.split(from).join(to);
  operations.push({from,to,count:expected,positions_in_input:positions,positions_in_output:positions.map((p,i)=>p+i*(to.length-from.length)),input_sha256:H(before).sha256,output_sha256:H(out).sha256});
 }
 let inverse=out;for(const op of [...operations].reverse()){
  if(H(inverse).sha256!==op.output_sha256)throw Error("Inverse output pin");
  for(const p of [...op.positions_in_output].reverse()){if(inverse.slice(p,p+op.to.length)!==op.to)throw Error("Inverse location");inverse=inverse.slice(0,p)+op.from+inverse.slice(p+op.to.length);}
  if(H(inverse).sha256!==op.input_sha256)throw Error("Inverse input pin");
 }
 if(inverse!==parent)throw Error("Complete inverse");
 return{source:out,derivation:{parent_sha256:H(parent).sha256,output_sha256:H(out).sha256,parent_bytes:H(parent).bytes,output_bytes:H(out).bytes,operations,operation_count:operations.length,replacement_count:operations.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,subject_calls:0}};
}
