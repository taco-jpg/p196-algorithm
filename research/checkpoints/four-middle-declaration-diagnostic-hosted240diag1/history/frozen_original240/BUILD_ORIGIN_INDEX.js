function assemble240Origins(F,B,refs,peerFiles,H){
 const old=JSON.parse(B.base_index),map=new Map(),author=new Set(["BUILD_CONTROLLERS.js","VERIFY_CURRENT_CONTROLS.js","AUTHOR_CURRENT_COMPARISONS.json","AUTHOR_CONTROL_ASSESSMENTS.json","AUTHOR_PREPARATION_OBSERVATIONS.json","AUTHOR_DATA_INPUT_RECIPE.json","AUTHOR_CONTROL_PREPARATION.json"]);
 for(const row of old.members){
  const shifted=Object.prototype.hasOwnProperty.call(F,row.path)||author.has(row.path)||row.path.startsWith("source/");
  const path=shifted?"history/original238/"+row.path:row.path;
  map.set(path,{...row,path,retained_original_path:row.path,retained_exact_custody_reused:true,fresh_whole_fetch_repeated:false});
 }
 const add=row=>{const prior=map.get(row.path);if(prior&&prior.git_blob_sha1!==row.git_blob_sha1)throw new Error("Origin conflict "+row.path);map.set(row.path,prior?{...prior,...row}:row);};
 for(const[path,raw]of Object.entries(peerFiles)){
  const p=H.fingerprint(raw);
  add({path:"reference/source240_peer_packet/"+path,...p,origin:{kind:"carrier_member",repository:"taco-jpg/p196-algorithm",carrier:"ae64f6862718b5ff74c5cfb6a54da1f520783bfd",member:path},whole_body_held:true,current_complete_carrier_checked:true,old_source_suite_repeated:false});
 }
 for(const[path,raw]of Object.entries(refs)){
  const p=H.fingerprint(raw);
  add({path,...p,origin:{kind:"standalone_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:p.git_blob_sha1},whole_body_held:true,retained_whole_readback_available:true,fresh_whole_fetch_repeated:false});
 }
 for(const[path,raw]of Object.entries(F)){
  const p=H.fingerprint(raw);
  add({path,...p,origin:{kind:"standalone_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:p.git_blob_sha1},current_author_body:true,whole_body_held:true});
 }
 return [...map.values()];
}
