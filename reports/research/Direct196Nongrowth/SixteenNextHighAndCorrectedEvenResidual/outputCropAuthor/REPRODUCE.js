function reproduceCorrectedCropOutput(rawByGitBlob, B) {
  const util=rawByGitBlob[B.utilities.git_blob];
  if(typeof util!=="string")throw Error("Missing hash/parser utility");
  const {H}=new Function(util+";return{H};")();
  const exact=(raw,p,label)=>{if(typeof raw!=="string")throw Error("Missing "+label);const q=H.textPin(raw);for(const k of["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error("Identity mismatch "+label+" "+k);return raw;};
  const get=(p,label)=>exact(rawByGitBlob[p.git_blob],p,label);
  exact(util,B.utilities,"utility");
  const I=JSON.parse(get(B.buildInput,"build input"));
  const out=new Function(get(B.builder,"builder")+";return buildCorrectedCropOutput;")()(I);
  for(const f of out.files){
    const expected=B.built.find(x=>x.path===f.path);
    if(!expected)throw Error("Unlisted output "+f.path);
    exact(f.raw,expected,f.path);
  }
  get(B.buildReceipt,"original construction receipt");
  const result=new Function(get(B.authorChecker,"author checker")+";return inspectCorrectedCropOutput;")()(JSON.parse(get(B.authorInput,"author input")));
  const raw=JSON.stringify(result,null,2)+"\n";
  exact(raw,B.authorReport,"author report");
  get(B.authorExecution,"original author execution");
  return{files:out.files,report:result,reportRaw:raw,nativeInvocations:0,oldProofReplays:0};
}
