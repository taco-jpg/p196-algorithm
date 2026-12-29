function resolve239HistoricalPinPaths(B,BS,F,refs,baselineIndex,H){
 const P=H.fingerprint,J=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const before=F["INPUT_BINDINGS.json"],input=JSON.parse(before),base=new Map(baselineIndex.members.map(r=>[r.path,r])),changes=[];
 const oldRaw=path=>B[path]??(path==="reference/currentRoot/ACCOUNTING.json"?BS.accounting:undefined)??(path==="CLOSED_ACCEPTED_OBJECT_MANIFEST.json"?BS.manifest:undefined);
 for(const[key,pin]of Object.entries(input.pins)){
  const path=input.pin_paths[key],raw=F[path]??refs[path];
  if(raw===undefined||same(pin,P(raw)))continue;
  const row=base.get(path),original=oldRaw(path);
  if(!row||!same(pin,row)||original===undefined||!same(pin,P(original)))throw Error("Unresolved historical pin "+key);
  const next="history/actual238repair02/"+path;
  if(refs[next]!==undefined&&refs[next]!==original)throw Error("History alias conflict "+next);
  refs[next]=original;input.pin_paths[key]=next;changes.push({key,before:path,after:next,pin});
 }
 const after=J(input);F["history/PRE_ORIGIN_PATH_RESOLUTION/INPUT_BINDINGS.json"]=before;F["INPUT_BINDINGS.json"]=after;
 F["HISTORICAL_PIN_PATH_RESOLUTION.json"]=J({schema:"p196-sole239-prefreeze-historical-pin-path-resolution-v1",status:"COMPLETE_METADATA_ONLY_CURRENT_HISTORY_SEPARATION",before:P(before),after:P(after),changes,changed_pin_values:0,runner_or_workflow_changes:0,source_or_audit_changes:0,qualification:"During prefreeze custody assembly,11 historical pin paths still named current replacement bodies. Each is moved only to the exact retained actual238repair02 preimage; all original pin values are unchanged. This is not a native or source finding."});
 return{files:F,refs,input,changes};
}
