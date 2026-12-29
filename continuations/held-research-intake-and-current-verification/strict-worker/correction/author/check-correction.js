return function(base,baseIndex,source,H) {
 const checks=[];function need(ok,name){checks.push({ok:!!ok,name});if(!ok)throw Error(name);}
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const baseSource=JSON.parse(base.raw),baseIx=JSON.parse(baseIndex.raw);
 need(same(H.pin(base.raw),source.predecessor_SOURCE),"complete predecessor SOURCE identity");
 need(same(H.pin(baseIndex.raw),source.predecessor_INDEX),"complete predecessor INDEX identity");
 need(same(baseIx.SOURCE,base.identity),"predecessor INDEX joins SOURCE");
 const records=new Map(source.records.map(r=>[r.path,r]));
 function body(path){const r=records.get(path);need(!!r&&same(H.pin(r.complete_utf8),r.identity),"complete correction record "+path);return r.complete_utf8;}
 const corr=JSON.parse(body("correction/correspondence.json"));
 need(corr.pairs.length===2&&corr.forward_spans===3&&corr.inverse_spans===3,"two whole correction pairs and three spans");
 const before=new Map([...baseSource.records,...baseSource.required_complete_external_records].map(r=>[r.path,r]));
 const catalog=new Map(source.current_record_catalog.map(r=>[r.path,r]));
 need(before.size===57&&catalog.size===57,"complete unchanged 57-role domain");
 const changed=new Set(corr.pairs.map(p=>p.path));
 for(const [path,r] of before){const current=catalog.get(path);need(!!current,"current role exists "+path);if(!changed.has(path))need(same(r.identity,current.identity),"unchanged complete predecessor selection "+path);}
 function apply(raw,spans){
  let bytes=H.utf8(raw);
  for(const s of spans){
   need(same(H.identity(bytes),s.before_identity),"complete sequential before identity");
   const a=H.utf8(s.removed_utf8),b=H.utf8(s.inserted_utf8),o=s.offset_utf8;
   need(Number.isInteger(o)&&o>=0&&equal(Array.from(bytes.slice(o,o+a.length)),Array.from(a)),"exact sequential span preimage");
   const next=new Uint8Array(bytes.length-a.length+b.length);next.set(bytes.slice(0,o));next.set(b,o);next.set(bytes.slice(o+a.length),o+b.length);bytes=next;
   need(same(H.identity(bytes),s.after_identity),"complete sequential after identity");
  }return bytes;
 }
 for(const p of corr.pairs){
  need(before.get(p.path)?.complete_utf8===p.complete_before_utf8&&same(before.get(p.path).identity,p.before_identity),"complete held predecessor pair "+p.path);
  need(same(H.pin(p.complete_before_utf8),p.before_identity)&&same(H.pin(p.complete_after_utf8),p.after_identity),"whole correction identities "+p.path);
  need(body(p.path)===p.complete_after_utf8&&same(catalog.get(p.path).identity,p.after_identity),"current whole afterbody "+p.path);
  need(equal(Array.from(apply(p.complete_before_utf8,p.forward)),Array.from(H.utf8(p.complete_after_utf8))),"complete forward correction "+p.path);
  need(equal(Array.from(apply(p.complete_after_utf8,p.inverse)),Array.from(H.utf8(p.complete_before_utf8))),"complete inverse correction "+p.path);
 }
 const recipePath="outer/templates/instantiation.recipe.json",manifestPath="outer/source-manifest.json";
 const oldRecipe=JSON.parse(before.get(recipePath).complete_utf8),recipe=JSON.parse(body(recipePath));
 const oldLiteral="a0d1ce116e718e55b4876eb8640947bb9502772d",currentLiteral=baseSource.current_selection.worker_manifest.git_blob;
 const expected=JSON.parse(JSON.stringify(oldRecipe));expected.order[6].action=expected.order[6].action.replace(oldLiteral,currentLiteral);
 need(currentLiteral==="8526bd8c0fa2e721f06d4b94cadb6b58e1722bdc"&&equal(recipe,expected),"only current step7 manifest literal corrected");
 need(recipe.order[6].action.includes(currentLiteral)&&!recipe.order[6].action.includes(oldLiteral),"current reproduction sentence agrees with executable manifest");
 const oldManifest=JSON.parse(before.get(manifestPath).complete_utf8),manifest=JSON.parse(body(manifestPath));
 const recipeIdentity=catalog.get(recipePath).identity;
 const expectedManifest=JSON.parse(JSON.stringify(oldManifest));
 expectedManifest.files["templates/instantiation.recipe.json"]={...expectedManifest.files["templates/instantiation.recipe.json"],...recipeIdentity};
 expectedManifest.current_strict_archival_owner_successor.current_recipe=recipeIdentity;
 need(equal(manifest,expectedManifest),"only two dependent current recipe pins changed");
 const expectedSelection={...baseSource.current_selection,recipe:recipeIdentity,outer_manifest:catalog.get(manifestPath).identity};
 need(equal(source.current_selection,expectedSelection),"whole current operative selection propagation");
 need(source.executable_changes===0&&source.actual_Python===null&&source.authority===null&&source.actual_controller===null,"no execution or control inference");
 need(source.preserved_worker_packet.git_blob===baseSource.current_selection.worker_packet.git_blob,"worker packet stays literal");
 return {status:"PASS",check_count:checks.length,checks,changed_records:2,unchanged_current_records:55,whole_correction_pairs:2,forward_spans:3,inverse_spans:3,executable_changes:0,actual_Python:null,actual_worker:null};
};