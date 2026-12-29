return function(H,originalInput,metadataRecords,literalRecords,baseCustody,config) {
 const fail=m=>{throw Error(m);},unique=new Map();
 const original={scope:originalInput.scope,dag:originalInput.dag,transitions:originalInput.transitions,ops:originalInput.observed_operations,commits:originalInput.commits,trees:originalInput.trees.map(t=>({sha:t.sha,entries:JSON.parse(t.complete_provider_utf8).tree.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})}))}))};
 const selected=p=>/^research\/checkpoints\/2fda-native-symbolic\/checkpoint15[5-8]_continuation\//.test(p)||/^\.github\/(?:scripts|workflows)\/.*checkpoint15[5-8]/.test(p);
 for(const o of original.ops.filter(o=>o.transition.startsWith("chronological-")&&selected(o.path)))for(const side of ["before","after"]){
  const t=o[side];if(!t)continue;const key=t.mode+":"+t.sha;
  let v=unique.get(key);if(!v){v={mode:t.mode,type:t.type,sha:t.sha,bytes:t.bytes,paths:[],uses:[]};unique.set(key,v);}
  if(v.bytes!==t.bytes||v.type!==t.type)fail("conflicting source tuple");
  if(!v.paths.includes(o.path))v.paths.push(o.path);
  v.uses.push({transition:o.transition,side,path:o.path});
 }
 const versions=[...unique.values()],catalogue=new Map(),modules=[];
 for(const cp of [155,156,157,158]){
  const at=name=>metadataRecords.find(r=>r.path.includes("checkpoint"+cp+"_")&&r.path.endsWith("/"+name));
  const catalogRecord=at(cp===158?"physical-artifacts.json":"catalog.json");
  const doc=JSON.parse(catalogRecord.complete_utf8);
  for(const row of doc.physical_artifacts){
   const old=catalogue.get(row.pin.blob);if(old&&(old.pin.sha256!==row.pin.sha256||old.pin.bytes!==row.pin.bytes))fail("catalog conflict");
   if(!old)catalogue.set(row.pin.blob,{pin:row.pin,observations:[]});
   catalogue.get(row.pin.blob).observations.push({catalog_blob:catalogRecord.identity.git_blob,...row});
  }
  const logical=at("logical-identities.json");
  modules.push(...JSON.parse(logical.complete_utf8).modules.map(m=>({checkpoint:cp,logical_blob:logical.identity.git_blob,...m})));
 }
 const whole=new Map([...metadataRecords,...literalRecords].map(r=>[r.identity.git_blob,r]));
 const own_pins=versions.filter(v=>!catalogue.has(v.sha)||modules.some(m=>m.source.blob===v.sha)).map(v=>{
  const r=whole.get(v.sha);if(!r)fail("missing complete required text "+v.sha);const p=H.pin(r.complete_utf8);
  if(p.git_blob!==v.sha||p.bytes!==v.bytes||p.sha256!==r.identity.sha256)fail("whole text identity");
  return p;
 });
 const selectedSet=new Set(versions.map(v=>v.sha));
 const prior_reuses=[...catalogue.values()].filter(c=>!selectedSet.has(c.pin.blob)).map(c=>{
  const proof=baseCustody.path_proofs.find(p=>p.identity.git_blob===c.pin.blob);
  if(!proof)fail("missing existing catalog path proof");
  return {original:c,canonical:[{canonical_path:proof.path,mode:proof.mode,identity:proof.identity}]};
 });
 return {original,versions,catalogue:[...catalogue.values()],own_pins,modules,selected_reuses:config.selected_reuses,prior_reuses,direct_imports:baseCustody.direct_import_map,qualifications:config.qualifications};
};