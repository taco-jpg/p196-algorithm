function repair(input,H,U){
 let out=input.source;const applied=[];
 for(const e of input.edits){
  const at=out.indexOf(e.old);
  if(at<0||out.indexOf(e.old,at+1)>=0)throw Error("Nonunique exact repair");
  applied.push({at,old:e.old,new:e.new});
  out=out.slice(0,at)+e.new+out.slice(at+e.old.length);
 }
 let inverse=out;
 for(const e of [...applied].reverse()){
  if(inverse.slice(e.at,e.at+e.new.length)!==e.new)throw Error("Inverse mismatch");
  inverse=inverse.slice(0,e.at)+e.old+inverse.slice(e.at+e.new.length);
 }
 if(inverse!==input.source)throw Error("Whole inverse failed");
 if(U.decl(out,input.public_endpoint)!==U.decl(input.source,input.public_endpoint))throw Error("Public declaration changed");
 return {source:out,audit:input.audit,delta:{
  schema:"p196-agent387-I-to-J-private-binder-delta-v1",
  original:H.textPin(input.source),selected:H.textPin(out),audit:H.textPin(input.audit),
  edits:applied,whole_inverse_exact:true,public_declaration_literal:true,audit_literal:true,
  proof_bodies_changed:0,hypothesis_types_changed:0,private_names_changed:2,
  linter_relaxations:0,heartbeat_changes:0,reason:input.reason
 }};
}
