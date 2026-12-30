function checkProviderIdentity(b,H){
 const c=[],add=(id,pass,evidence)=>c.push({id,pass:!!pass,evidence}),pe=(a,z)=>["git_blob","bytes","sha256"].every(k=>a[k]===z[k]),eq=(a,z)=>JSON.stringify(a)===JSON.stringify(z);
 for(const f of b.files)for(const k of ["git_blob","bytes","sha256"])add("whole:"+f.module+":"+k,H.pin(f.text)[k]===f.pin[k],f.pin);
 for(const r of [...b.api.own,...b.api.direct_called]){
  const f=b.files.find(x=>x.pin.git_blob===r.source.git_blob);
  add("api-module:"+r.name,!!f&&f.module===r.module,r.source);
  add("api-split:"+r.name,r.type+r.separator+r.body===r.full,r.full_pin);
  for(const [v,p]of [["full","full_pin"],["type","type_pin"],["body","body_pin"]])add("api-pin:"+r.name+":"+v,pe(H.pin(r[v]),r[p]),r[p]);
  const u=f&&H.utf8(f.text).slice(r.start_utf8,r.end_utf8),v=H.utf8(r.full);
  add("api-interval:"+r.name,!!u&&u.length===v.length&&u.every((a,i)=>a===v[i]),{start:r.start_utf8,end:r.end_utf8});
 }
 for(const r of b.inherited.called){
  const q=r.qualified_name;
  add("retained-split:"+q,r.type+r.separator+r.body===r.full,r.full_pin);
  for(const [v,p]of [["full","full_pin"],["type","type_pin"],["body","body_pin"]])add("retained-pin:"+q+":"+v,pe(H.pin(r[v]),r[p]),r[p]);
  add("retained-source:"+q,b.inherited.source_identities.some(f=>f.module===r.module&&pe(f.pin,r.source)),r.source);
  const f=b.files.find(f=>f.pin.git_blob===r.source.git_blob);
  if(f){const u=H.utf8(f.text).slice(r.start_byte,r.end_byte),v=H.utf8(r.full);add("retained-interval:"+q,u.length===v.length&&u.every((x,i)=>x===v[i]),{start:r.start_byte,end:r.end_byte});}
 }
 const namespaces=["W20ScalarT240.Terminal22Selected16FreshPhase23Code1Closed","W20ScalarT240.Terminal22Selected16EarlierAnyPhaseExclusion","W20ScalarT240.Terminal22Selected16FreshPhase24Reduced"];
 for(let i=0;i<3;i++){
  const f=b.files[i],ix=b.indexes[i].subject;
  add("index-pin:"+i,pe(f.pin,ix.source||ix.pin),ix.source||ix.pin);
  add("imports:"+i,eq([...f.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),ix.imports),ix.imports);
  add("module:"+i,f.module===ix.module,ix.module);
  add("namespace:"+i,f.text.includes("namespace "+namespaces[i]+"\n")&&f.text.trimEnd().endsWith("end "+namespaces[i]),namespaces[i]);
  add("prints:"+i,eq([...f.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>namespaces[i]+"."+m[1]),ix.axiom_commands||ix.prints),ix.axiom_commands||ix.prints);
  add("no-escape:"+i,!/(\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|^axiom\s)/m.test(f.text),"no subject escape");
 }
 return c;
}
