async function loadNative24RootReview(read,inputPin){
 const cache=new Map(),get=async p=>{let w=cache.get(p.git_blob);if(w)return w;w=await read(p);try{w.data=JSON.parse(w.raw);}catch{}cache.set(p.git_blob,w);return w;};
 const locator=await get(inputPin),L=locator.data,pins=new Map(),add=p=>pins.set(p.git_blob,p);
 for(const p of Object.values(L.authority_documents))add(p);
 for(const p of [L.prior_manifest,L.controller_before,L.current_parent_qualification,L.authority_block])add(p);
 for(const p of Object.values(L.primary))add(p);for(const p of Object.values(L.whole_inverses))add(p);
 for(const t of L.targets)for(const k of ["source","driver","API","peer","closure"])add(t[k]);
 const ps=[...pins.values()];for(let i=0;i<ps.length;i+=8){const rs=await Promise.allSettled(ps.slice(i,i+8).map(get));for(const r of rs)if(r.status!=="fulfilled")throw r.reason;}
 const at=p=>cache.get(p.git_blob),d={};
 for(const[k,p]of Object.entries(L.authority_documents))d[k]=at(p);
 d.authority_documents=Object.fromEntries(Object.entries(L.authority_documents).map(([k,p])=>[k,at(p)]));
 d.authority_checkpoint=L.authority_checkpoint;d.prior_manifest=at(L.prior_manifest);d.controller_before=at(L.controller_before);d.current_parent_qualification=at(L.current_parent_qualification);d.authority_block=at(L.authority_block).raw;
 d.primary=Object.fromEntries(Object.entries(L.primary).map(([k,p])=>[k,at(p)]));d.manifest=d.primary.manifest;d.text_inverses=Object.fromEntries(Object.entries(L.whole_inverses).map(([k,p])=>[k,at(p).data]));
 d.targets=L.targets.map(t=>({...t,source:at(t.source),driver:at(t.driver),API:at(t.API),peer:at(t.peer)}));d.closures=Object.fromEntries(L.targets.map(t=>[t.key,at(t.closure)]));d.flat_release_checks=L.flat_release_checks;return d;
}
