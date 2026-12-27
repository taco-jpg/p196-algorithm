function fixLocatorAndPropagate(S,D,I,H,U){
 const {put,patch}=U;
 S.history.push({id:"PREPUBLICATION_EVIDENCE_COMMIT_PROVENANCE",scope:"Metadata-only author construction finding before any current comparison run",
  issue:"Generic evidence insertion had assigned the mathematical source commit to some separately published evidence blobs. Exact Git blob locators and package aliases were correct; that unrelated commit was removed.",
  before_requirements:S.raws["requirements.json"],old_successful_checks_replayed:0});
 const req=JSON.parse(S.raws["requirements.json"].raw),old=S.raws["requirements.json"].pin;
 for(const x of Object.values(req.contents))if(x.package_path)delete x.commit;
 put("requirements.json",req);
 const changes=[[old,S.raws["requirements.json"].pin]];
 function js(x,cs){
  if(typeof x==="string"){for(const[a,b]of cs){if(x===a.sha256)return b.sha256;if(x===a.git_blob)return b.git_blob;}return x;}
  if(Array.isArray(x))return x.map(v=>js(v,cs));
  if(x&&typeof x==="object"){const y={};for(const[k,v]of Object.entries(x))y[k]=js(v,cs);
   for(const[a,b]of cs)if(x.sha256===a.sha256){if("bytes"in y)y.bytes=b.bytes;if("git_blob"in y)y.git_blob=b.git_blob;}
   return y;}return x;
 }
 let active=changes,round=0;
 while(active.length){if(++round>20)throw Error("Metadata dependency cycle");
  const next=[];
  for(const[path,r]of Object.entries(S.raws)){
   if(r.origin==="EXACT_ACCEPTED_RAW_ADOPTED_WITHOUT_REPLAY")continue;
   const before=r.pin;
   if(path.endsWith(".json")){const v=JSON.parse(r.raw),out=js(v,active),raw=JSON.stringify(out,null,2)+"\n";if(raw!==r.raw)put(path,out);}
   else if(S.derivations[path]){
    for(const[a,b]of active)if(a.sha256!==b.sha256&&S.raws[path].raw.includes(a.sha256))patch(path,a.sha256,b.sha256,null,"propagate corrected locator metadata");
    if(path==="restore_inputs.py"){const bytes=S.raws["checkout_payload_index.json"].pin.bytes;
     const m=S.raws[path].raw.match(/CHECKOUT_INDEX_BYTES = (\d+)/);
     if(m&&Number(m[1])!==bytes)patch(path,m[0],"CHECKOUT_INDEX_BYTES = "+bytes,1,"exact current index byte count");}
   }
   if(S.raws[path].pin.sha256!==before.sha256)next.push([before,S.raws[path].pin]);
  }
  if(S.outer_requests_pending){for(const k of ["ops","decoder"])S.outer_requests_pending[k]=js(S.outer_requests_pending[k],active);}
  changes.push(...next);active=next;
 }
 S.locator_correction={dependency_rounds:round,changed_identity_edges:changes.length,raw_before_preserved:true};
 return S;
}