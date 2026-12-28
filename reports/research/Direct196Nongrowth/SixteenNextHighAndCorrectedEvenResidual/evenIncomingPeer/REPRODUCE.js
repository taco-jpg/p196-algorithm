function reproduceEvenExitPredecessorReview(rawByGitBlob, B) {
  const util=rawByGitBlob[B.utilities.git_blob];
  if(typeof util!=="string")throw Error("Missing hash/parser utility");
  const {H}=new Function(util+";return{H};")();
  const exact=(raw,p,label)=>{
    if(typeof raw!=="string")throw Error("Missing "+label);
    const a=H.textPin(raw);
    for(const k of ["bytes","sha256","git_blob"])if(a[k]!==p[k])throw Error("Identity mismatch "+label+" "+k);
    return raw;
  };
  exact(util,B.utilities,"utility");
  const get=(p,label)=>exact(rawByGitBlob[p.git_blob],p,label);
  const manifest=JSON.parse(get(B.inputManifest,"input parts manifest"));
  const inputRaw=manifest.parts.map(p=>get(p,p.path)).join("");
  exact(inputRaw,manifest.wholeComputed,"reconstructed complete input");
  const primary=new Function(get(B.primaryChecker,"primary checker")+";return inspectEvenExitPredecessor;")()(JSON.parse(inputRaw));
  exact(JSON.stringify(primary,null,2)+"\n",B.expectedPrimary,"preserved primary output");
  const target=new Function(get(B.targetChecker,"target checker")+";return resolvePredecessorPremiseLocation;")()(JSON.parse(get(B.targetInput,"target input")));
  exact(JSON.stringify(target,null,2)+"\n",B.expectedTarget,"target output");
  const selected=new Function(get(B.assembler,"report assembler")+";return assembleEvenExitPredecessorReview;")()(primary,target,JSON.parse(get(B.assemblyBindings,"assembly bindings")));
  const reportRaw=JSON.stringify(selected,null,2)+"\n";
  exact(reportRaw,B.expectedSelected,"selected report");
  return{report:selected,reportRaw,pin:H.textPin(reportRaw),nativeInvocations:0,ancestorReplays:0};
}
