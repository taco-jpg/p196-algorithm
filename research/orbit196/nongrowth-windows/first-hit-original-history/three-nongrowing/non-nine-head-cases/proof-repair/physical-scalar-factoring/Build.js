function buildHeadR3(I,U){
 const sig=U.signature(I.parentSource,I.publicName),end=I.parentSource.indexOf("\n#print axioms "+I.publicName,sig.end);
 if(end<0)throw Error("Public proof end absent");
 let body=I.parentSource.slice(sig.end,end);
 for(const p of I.patches){const n=U.count(body,p.old);if(n!==(p.count||1))throw Error(p.label+": expected "+(p.count||1)+", got "+n);body=body.split(p.old).join(p.next);}
 let source=I.parentSource.slice(0,sig.end)+body+I.parentSource.slice(end);
 source=U.one(source,"private theorem last_carry",I.privateHelpers+"private theorem last_carry","insert narrow physical helpers");
 return{source,audit:I.audit,patches:I.patches.length,publicName:I.publicName};
}