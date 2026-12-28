function buildCorrectedCropOutput(I) {
  const {H,U}=new Function(I.utilities.raw+";return{H,U};")();
  const check=(raw,p)=>{const q=H.textPin(raw);for(const k of["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error("Identity mismatch "+k);return q;};
  check(I.utilities.raw,I.utilities.pin);
  for(const d of Object.values(I.dependencies))check(d.raw,d.pin);
  const files=[],endpoints=[];
  for(const s of I.sources) {
    check(s.raw,s.expectedSource);
    const sig=U.signature(s.raw,s.endpoint);
    if(sig.names.length!==s.arity)throw Error("Full arity mismatch");
    const anchor="theorem "+s.endpoint;
    const start=s.raw.indexOf(anchor)+anchor.length;
    const end=s.raw.indexOf(" := by\n",start);
    if(start<anchor.length||end<start)throw Error("Exact public proof boundary absent");
    const header=s.raw.slice(start,end);
    const audit="import "+s.module+"\n\n"+s.opens+"\nset_option autoImplicit false\nset_option Elab.async false\n\nexample"+header+" := by\n  exact "+s.module+"."+s.endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+s.module+"."+s.endpoint+"\n";
    check(audit,s.expectedAudit);
    files.push({path:"sources/"+s.path,raw:s.raw,pin:H.textPin(s.raw)});
    files.push({path:"audits/"+s.id+".lean",raw:audit,pin:H.textPin(audit)});
    endpoints.push({module:s.module,name:s.endpoint,arity:s.arity,arguments:sig.names,literalFullHeader:header,source:H.textPin(s.raw),audit:H.textPin(audit),status:"SOURCE_ONLY_UNCOMPILED"});
  }
  check(I.counterexample.raw,I.counterexample.pin);
  files.push({path:I.counterexample.path,raw:I.counterexample.raw,pin:I.counterexample.pin});
  const metadata={schema:"p196-corrected-crop-output-source-metadata-v1",author:387,endpoints,dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),boundary:"K>=2; terminal1 iff U_r=8 and reflected U_(r+1)=1. Nongrowth is not assumed for the crop carry result.",followingMaps:"Require both original U nongrowth and cropped U nongrowth. Boundary+1 and exact interior maps follow; no new whole guard is assigned.",counterexample:I.counterexample.pin,history:I.history,limits:I.limits};
  const raw=JSON.stringify(metadata,null,2)+"\n";
  files.push({path:"METADATA.json",raw,pin:H.textPin(raw)});
  return {schema:"p196-corrected-crop-output-build-v1",files,metadata,nativeInvocations:0,oldProofReplays:0};
}
