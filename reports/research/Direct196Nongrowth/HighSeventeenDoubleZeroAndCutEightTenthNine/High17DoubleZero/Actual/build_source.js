function buildHigh17DoubleZeroActual(input) {
  const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
  U.exactPin(input.parentSource.raw,input.parentSource.pin,"parent source");
  U.exactPin(input.parentAudit.raw,input.parentAudit.pin,"parent audit");
  const marker="\n#print axioms actual_high_seventeen_zero_guard_profiles\n";
  if(input.parentSource.raw.split(marker).length!==2)throw Error("unique insertion point");
  const insertion="\n"+input.helpers+"\n"+input.declaration+"\n\n#print axioms "+input.endpoint+"\n";
  const source=input.parentSource.raw.replace(marker,insertion+marker);
  if(source.replace(insertion,"")!==input.parentSource.raw)throw Error("complete source inverse");
  const sig=U.signature(source,input.endpoint);
  if(sig.names.length!==7)throw Error("full7 interface");
  const audit=input.parentAudit.raw+"\nexample"+sig.binderText+" : "+sig.returnType+" := by\n  exact "+input.module+"."+input.endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+input.module+"."+input.endpoint+"\n";
  const names=["actual_high_seventeen_zero_guard_profiles",input.endpoint];
  const endpoints=names.map(name=>{const s=U.signature(source,name);return {name,arity:s.names.length,arguments:s.names,header:s.header,return_type:s.returnType};});
  const metadata=U.json({schema:"p196-high17-double-zero-actual-additive-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,source:H.textPin(source),audit:H.textPin(audit),endpoints,parent_source:input.parentSource.pin,parent_audit:input.parentAudit.pin,complete_source_inverse:true,complete_parent_audit_prefix:true,new_premise:"The SAME F9 equals0 is conclusion-side. Width12 is derived from canonical symmetry. The original future palindrome supplies guards7/8/10 through the unchanged literal transport.",native:0});
  return {source,audit,metadata};
}
