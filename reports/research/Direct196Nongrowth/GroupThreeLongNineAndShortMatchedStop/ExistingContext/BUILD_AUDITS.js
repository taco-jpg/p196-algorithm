function buildContextAudits(input){
 const{H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 return input.modules.map(m=>{
  U.exactPin(m.raw,m.pin,m.module);
  const namespace=(m.raw.match(/^namespace\s+(\S+)/m)||[])[1];
  if(!namespace)throw Error("Namespace "+m.module);
  const opens=[...m.raw.matchAll(/^open\s+(.+)$/gm)].map(x=>"open "+x[1]);
  const parts=namespace.split("."),scopes=parts.map((_,i)=>"open "+parts.slice(0,i+1).join("."));
  const names=[...m.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  const signatures=names.map(n=>U.signature(m.raw,n));
  const audit="import "+m.module+"\n\nset_option autoImplicit false\n"+scopes.join("\n")+"\n"+opens.join("\n")+"\n\n"+
    signatures.map((s,i)=>"example"+s.binderText+" : "+s.returnType+" := by\n  exact "+namespace+"."+names[i]+" "+s.names.join(" ")+"\n\n#print axioms "+namespace+"."+names[i]).join("\n\n")+"\n";
  return{module:m.module,source:m.pin,source_namespace:namespace,audit, audit_pin:H.textPin(audit),
    endpoints:signatures.map((s,i)=>({name:namespace+"."+names[i],arguments:s.names,arity:s.names.length,header:s.header,return_type:s.returnType})),status:"EXISTING_SOURCE_IDENTITY_ONLY_CURRENT_OBJECT_UNBOUND"};
 });
}