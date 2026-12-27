/* Source-only reconstruction; no actual verifier or decoder invocation. */
function loadCriticalAncestry3NativeActualSourceInput(manifest,bodies,U) {
 const need=(v,m)=>{if(!v)throw Error(m);};
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
 need(manifest.schema==="p196-critical-ancestry3-native-actual-controls-source-manifest-v1","Wrong source manifest");
 need(manifest.base_assembly.parts.length===6&&manifest.base_assembly.record.bytes===4441664,"Exact six-part base");
 need(norm(manifest.base_assembly.record).computed_git_blob==="24d0c080dd70d35329a8c27901971db2244d75c9","Wrong source assembly pin");
 let text="",offset=0;
 for(const[i,p]of manifest.base_assembly.parts.entries()){
  need(p.index===i+1&&p.offset===offset&&p.record.bytes>0&&p.record.bytes<=900000,"Invalid part sequence/bound");
  const raw=bodies[norm(p.record).computed_git_blob];need(typeof raw==="string","Missing complete source part");
  const b=U.utf8Encode(raw,900000);U.assertIdentity(U.rawIdentity(b),norm(p.record),"Complete source part");
  offset+=b.length;text+=raw;
 }
 need(offset===manifest.base_assembly.record.bytes,"Incomplete base assembly");
 U.assertIdentity(U.rawIdentity(U.utf8Encode(text,16777216)),norm(manifest.base_assembly.record),"Complete base source input");
 const input=JSON.parse(text);need(!Object.prototype.hasOwnProperty.call(input,"owner_amendment"),"Ambiguous source owner amendment");
 const r=manifest.owner_amendment.record,body=bodies[norm(r).computed_git_blob];need(typeof body==="string","Missing complete source ownership amendment");
 U.assertIdentity(U.rawIdentity(U.utf8Encode(body,1048576)),norm(r),"Complete metadata-only owner amendment");
 need(norm(r).computed_git_blob==="bdc97435741474583b54030aa9533549e1f941a5","Wrong final owner amendment");
 input.owner_amendment={record:r,body};
 U.assertIdentity(U.rawIdentity(U.utf8Encode(JSON.stringify(input,null,2)+"\n",16777216)),norm(manifest.selected_logical_input.record),"Complete selected logical source input");
 return input;
}
