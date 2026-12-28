"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const source=input.source,names=input.public_names;
const signatures=names.map(n=>U.signature(source,n));
const audit=input.audit_prelude+"\n"+signatures.map((s,i)=>
  "example"+s.binderText+" : "+s.returnType+" := by\n  exact @"+input.namespace+"."+names[i]+" "+s.names.join(" ")
).join("\n\n")+"\n\n"+names.map(n=>"#print axioms "+input.namespace+"."+n).join("\n")+"\n";
return {source,audit,publics:signatures.map((s,i)=>({name:names[i],arity:s.names.length,names:s.names,header:s.header})),
 source_pin:H.textPin(source),audit_pin:H.textPin(audit)};