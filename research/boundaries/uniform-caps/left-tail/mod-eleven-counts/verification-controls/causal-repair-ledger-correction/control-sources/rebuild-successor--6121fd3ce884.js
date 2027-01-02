function rebuildCausalLedgerRepair(oldController,oldManifest,controllerDelta,manifestDelta,H){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 if(!same(H(oldController),controllerDelta.before)||!same(H(oldManifest),manifestDelta.before))throw Error("Exact immutable predecessor required");
 let code=oldController;
 for(const r of [...controllerDelta.spans].reverse()){
  if(code.slice(r.old_offset,r.old_offset+r.before.length)!==r.before)throw Error("Original span differs");
  code=code.slice(0,r.old_offset)+r.after+code.slice(r.old_offset+r.before.length);
 }
 const manifest=JSON.parse(oldManifest);
 for(const r of manifestDelta.changes){
  const path=r.pointer.slice(1).split("/"),key=path.pop();let owner=manifest;
  for(const p of path)owner=owner[p];
  if(r.before&&r.before.absent===true){if(key in owner)throw Error("Expected absent field");}
  else if(!same(owner[key],r.before))throw Error("Original manifest field differs "+r.pointer);
  if(r.after&&r.after.absent===true)delete owner[key];else owner[key]=r.after;
 }
 const text=JSON.stringify(manifest,null,2)+"\n";
 if(!same(H(code),controllerDelta.after)||!same(H(text),manifestDelta.after))throw Error("Reconstructed identity differs");
 return{controller:code,manifest:text,repository_mutations:0,native_execution:false};
}
