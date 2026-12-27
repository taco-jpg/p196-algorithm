function buildAdditiveActual(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 for(const d of input.dependencies)U.exactPin(d.raw,d.pin,d.role);
 const ok=(p,s)=>{if(!p)throw Error(s);};
 const marker="\n#print axioms "+input.parentName+"\n";
 ok(input.parentSource.split(marker).length===2,"source marker");
 const addition=input.endpoints.map(e=>e.declaration).join("\n\n")+"\n\n"+input.endpoints.map(e=>"#print axioms "+e.name).join("\n")+"\n";
 const importPrefix=(input.additionalImports||[]).map(x=>"import "+x+"\n").join("");
 const unprefixedSource=input.parentSource.replace(marker,"\n"+addition+marker);
 const source=importPrefix+unprefixedSource;
 ok(source.slice(importPrefix.length).replace("\n"+addition+marker,marker)===input.parentSource,"source inverse");
 const auditAddition=input.endpoints.map(e=>{const s=U.signature(source,e.name);ok(s.names.length===e.arity,"new arity");return"example"+s.binderText+" : "+s.returnType+" := by\n  exact "+input.module+"."+e.name+" "+s.names.join(" ")+"\n\n#print axioms "+input.module+"."+e.name;}).join("\n\n")+"\n";
 const audit=input.parentAudit+"\n"+auditAddition;
 const endpoints=[{name:input.parentName,arity:input.parentArity},...input.endpoints].map(e=>{const s=U.signature(source,e.name);ok(s.names.length===e.arity,"complete arity");return{name:e.name,arity:s.names.length,arguments:s.names,header:s.header,return_type:s.returnType};});
 return{source,audit,metadata:U.json({schema:"p196-additive-actual-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,additional_imports:input.additionalImports||[],source:H.textPin(source),audit:H.textPin(audit),endpoints,dependencies:input.dependencies.map(d=>({role:d.role,...d.pin})),source_inverse_exact:true,parent_audit_literal:true,native:0})};
}