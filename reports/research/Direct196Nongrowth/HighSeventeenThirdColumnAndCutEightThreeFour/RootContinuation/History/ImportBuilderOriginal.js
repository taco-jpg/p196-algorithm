function buildAdditivePhysicalEndpointWithImports(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 U.exactPin(input.parentSource.raw,input.parentSource.pin,"parent source");
 U.exactPin(input.parentAudit.raw,input.parentAudit.pin,"parent audit");
 for(const x of input.dependencies||[])U.exactPin(x.raw,x.pin,x.role);
 const end="\nend "+input.module+"\n";if(input.parentSource.raw.split(end).length!==2)throw Error("unique namespace end");
 const addition="\n"+input.declaration+"\n#print axioms "+input.endpoint+"\n";
 const prelude=(input.extraImports||[]).map(x=>"import "+x+"\\n").join("").replaceAll("\\\\n","\\n");
 const source=prelude+input.parentSource.raw.replace(end,addition+end);
 if(source.slice(prelude.length).replace(addition,"")!==input.parentSource.raw)throw Error("complete source inverse");
 const sig=U.signature(source,input.endpoint);if(sig.names.length!==input.arity)throw Error("new endpoint arity");
 const audit=input.parentAudit.raw+"\nexample"+sig.binderText+" : "+sig.returnType+" := by\n  exact "+input.module+"."+input.endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+input.module+"."+input.endpoint+"\n";
 const endpoints=[...source.matchAll(/^theorem\s+(\S+)/gm)].map(m=>{const s=U.signature(source,m[1]);return {name:m[1],arity:s.names.length,arguments:s.names,header:s.header,return_type:s.returnType};});
 const metadata=U.json({schema:"p196-additive-physical-endpoint-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,source:H.textPin(source),audit:H.textPin(audit),endpoints,parent_source:input.parentSource.pin,parent_audit:input.parentAudit.pin,complete_source_inverse:true,complete_parent_audit_prefix:true,imports_added:input.extraImports||[],dependencies:(input.dependencies||[]).map(x=>({role:x.role,...x.pin})),native:0});
 return{source,audit,metadata};
}
