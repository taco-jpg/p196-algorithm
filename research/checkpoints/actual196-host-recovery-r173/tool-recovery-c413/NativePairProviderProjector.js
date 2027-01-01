function(providers,donors,routes){
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const raw_files={},archives={},missing=[];
 for(const p of providers)for(const role of["source","object"]){const q=pin(p[role]),key=q.git_blob;let donorRow=null;
  for(const d of donors){const row=d.raw_files[key];if(row&&eq(pin(row.pin),q)){donorRow=row;break;}}
  const route=routes.find(r=>eq(pin(r.pin),q));const chosen=donorRow||route;
  if(!chosen){missing.push({module:p.module,role,pin:q});continue;}
  if(raw_files[key]){raw_files[key].roles.push({module:p.module,role});continue;}
  raw_files[key]={pin:q,recipe:JSON.parse(JSON.stringify(chosen.recipe)),roles:[{module:p.module,role}]};
  if(chosen.recipe.kind==="archive_member"){const name=chosen.recipe.archive,member=chosen.recipe.member;
   const original=donors.map(d=>d.archives[name]).find(a=>a&&a.members[member]&&a.members[member].git_blob===key);
   if(!original)throw Error("original archive member absent "+member);
   if(!archives[name])archives[name]={manifest_pin:original.manifest_pin,inventory_pin:original.inventory_pin,members:{}};
   archives[name].members[member]=original.members[member];
  }
 }
 const bytes=Object.values(raw_files).reduce((n,r)=>n+r.pin.bytes,0);
 const plan={schema:"p196-existing-accepted-input-transports-v1",provider_count:providers.length,maximum_restored_raw_bytes:bytes,accepted_provider_builds:0,accepted_provider_replays:0,archives,raw_files};
 return{plan,missing,roles:Object.keys(raw_files).length,carrier_members:Object.keys(archives.carrier85?.members||{}).length,ceiling_ok:bytes<=176*1024*1024&&Object.keys(raw_files).length<=400&&Object.values(raw_files).every(r=>r.pin.bytes<=16*1024*1024)&&Object.values(archives).every(a=>Object.keys(a.members).length<=170)};
}