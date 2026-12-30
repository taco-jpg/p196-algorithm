function reviewRoot58Four(packet,failurePacket,record,registry,ledger,selection,readbacks,H){
 const checks=[],add=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const identity=(p,raw,pin)=>{add(p+".bytes",H.utf8ByteLength(raw)===pin.bytes);add(p+".sha256",H.sha256Text(raw)===pin.sha256);};
 const providers=new Map(registry.map(r=>[r.module,r])),sdk=new Set(["Std","Lean"]),seen=new Set(),active=new Set(),order=[],edges=[];
 const preservation=[],evidence=[];
 add("subject.indices",eq(packet.repairs.map(r=>r.index),[0,2,11,14]));
 add("original.run",packet.original_run===52810526673&&packet.original_run===record.original_run);
 add("original.head",packet.original_head==="19c1bd28a148c2634ac955411ffa39fc975f2010"&&packet.original_head===record.original_head);
 add("registry.count",registry.length===1022);add("ledger.count",ledger.consumed_source_ids.length===683);
 function walk(m){
  if(sdk.has(m))return;if(seen.has(m))return;
  if(active.has(m)){add("provider.cycle."+m,false);return;}
  const p=providers.get(m);add("provider.exists."+m,!!p);if(!p)return;
  active.add(m);
  for(const i of p.imports){edges.push({from:m,to:i});walk(i);}
  active.delete(m);seen.add(m);order.push(m);
 }
 for(const r of packet.repairs){
  const p="repair."+r.index,old=packet.full_originals.find(x=>x.module===r.module),now=packet.full_repaired_sources.find(x=>x.index===r.index),failure=failurePacket.failures.find(x=>x.index===r.index),read=readbacks[r.index];
  identity(p+".old",old.full_source,r.original_source);identity(p+".new",now.full_source,r.source);
  add(p+".embedded.identities",eq(old.source,r.original_source)&&eq(now.source,r.source));
  add(p+".independent.readback",read.readback&&read.raw===now.full_source&&eq(read.identity,r.source));
  add(p+".failure.full.original",failure.full_source===old.full_source&&eq(failure.source,r.original_source)&&failure.module===r.module);
  add(p+".fresh.identity",r.original_source.git_blob!==r.source.git_blob&&!ledger.consumed_source_ids.includes(r.source.git_blob));
  add(p+".old.consumed",ledger.consumed_source_ids.includes(r.original_source.git_blob));
  add(p+".new.not.accepted",!registry.some(x=>eq(x.source,r.source)));
  const originalSelected=selection.subjects[r.index];
  add(p+".frozen.source",originalSelected.module===r.module&&eq(originalSelected.source,r.original_source));
  let forward=old.full_source,totalSites=0;
  for(const [i,e]of r.edits.entries()){
   add(p+".edit."+i+".count",forward.split(e.before).length-1===e.count,{expected:e.count});totalSites+=e.count;
   forward=forward.split(e.before).join(e.after);
  }
  add(p+".whole.forward",forward===now.full_source);
  let reverse=now.full_source;
  for(const [i,e]of [...r.edits].reverse().entries()){
   add(p+".inverse."+i+".count",reverse.split(e.after).length-1===e.count,{expected:e.count});
   reverse=reverse.split(e.after).join(e.before);
  }
  add(p+".whole.inverse",reverse===old.full_source);
  const oi=H.parseModule(old.full_source),ni=H.parseModule(now.full_source),changed=[];
  add(p+".imports",eq(oi.imports,ni.imports)&&eq(oi.imports,old.imports));
  add(p+".options",eq(oi.options,ni.options));
  add(p+".audit.order",eq(oi.audits,ni.audits)&&ni.audits.length===r.ordered_audits);
  add(p+".declaration.count",oi.declarations.length===ni.declarations.length&&oi.declarations.length===r.declaration_headers_preserved);
  const ds=[];
  for(let i=0;i<oi.declarations.length;i++){
   const a=oi.declarations[i],b=ni.declarations[i];
   add(p+".declaration.order."+i,a.name===b.name&&a.kind===b.kind);
   add(p+".declaration.header."+a.name,a.header===b.header);
   const bodyChanged=a.full_block!==b.full_block;if(bodyChanged)changed.push(a.name);
   else add(p+".other.body."+a.name,a.full_block===b.full_block);
   ds.push({name:a.name,kind:a.kind,old_header:a.header,new_header:b.header,changed:bodyChanged,full_old_declaration:a.full_block,full_new_declaration:b.full_block});
  }
  add(p+".no.new.unsafe",!/\b(sorry|admit|axiom|native_decide)\b/.test(now.full_source));
  add(p+".existing.kernel.tokens",(old.full_source.match(/decide \+kernel/g)||[]).length===(now.full_source.match(/decide \+kernel/g)||[]).length);
  const ns=/^namespace\s+([^\s]+)/m.exec(old.full_source)[1];
  for(const k of ["receipt","consumed_marker","stdout","stderr"])identity(p+"."+k,failure[k].full_raw,failure[k].pin);
  const rec=JSON.parse(failure.receipt.full_raw),mark=JSON.parse(failure.consumed_marker.full_raw),disposition=record.dispositions.find(x=>x.index===r.index);
  add(p+".receipt.source",rec.module===r.module&&eq(rec.source,r.original_source));
  add(p+".receipt.rejected",rec.status==="REJECTED"&&rec.exit_code===1&&rec.adoptable_object===false);
  add(p+".receipt.invocations",rec.original_invocations===1&&rec.accepted_provider_invocations===0);
  add(p+".receipt.stdout",rec.stdout.bytes===failure.stdout.pin.bytes&&rec.stdout.sha256===failure.stdout.pin.sha256);
  add(p+".marker.source",mark.target.module===r.module&&eq(mark.target.source,r.original_source));
  add(p+".marker.audits",eq(mark.target.audits,oi.audits.map(a=>ns+"."+a)));
  add(p+".marker.imports",eq(mark.target.imports,oi.imports));
  add(p+".marker.no.reentry",mark.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&mark.reentry_allowed===false);
  add(p+".marker.command",mark.command.length===6&&mark.command[1]==="-j"&&mark.command[2]==="1"&&mark.command[3]==="-o"&&mark.command[5]===r.module.replaceAll(".","/")+".lean");
  add(p+".canonical.disposition",disposition.classification==="CONSUMED_COMPLETE"&&disposition.raw_status==="REJECTED"&&eq(disposition.source,r.original_source));
  for(const [key,file]of [["receipt","RECEIPT.json"],["consumed_marker","SOURCE_CONSUMED.json"],["stdout","STDOUT.txt"],["stderr","STDERR.txt"]])add(p+".canonical."+key,eq(disposition.files[file],failure[key].pin));
  add(p+".canonical.original",eq(disposition.files["SOURCE.lean.txt"],r.original_source));
  const locations=[...failure.stdout.full_raw.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(m=>({line:Number(m[1]),column:Number(m[2]),message:m[3]}));
  add(p+".measured.errors.present",locations.length>0);
  for(const [i,loc]of locations.entries()){
   const off=old.full_source.split("\n").slice(0,loc.line-1).join("\n").length+1;
   const owner=[...oi.declarations].reverse().find(d=>old.full_source.indexOf(d.full_block)<=off);
   add(p+".diagnostic.changed.body."+i,!!owner&&changed.includes(owner.name),{location:loc,declaration:owner?.name});
  }
  preservation.push({index:r.index,module:r.module,old:r.original_source,new:r.source,declaration_count:oi.declarations.length,changed_bodies:changed,unchanged_bodies:oi.declarations.length-changed.length,ordered_audits:oi.audits,sites:totalSites,imports:oi.imports,options:oi.options,declarations:ds,diagnostics:locations});
  evidence.push(failure);
  oi.imports.forEach(walk);
 }
 add("totals.headers",preservation.reduce((n,r)=>n+r.declaration_count,0)===42);
 add("totals.audits",preservation.reduce((n,r)=>n+r.ordered_audits.length,0)===20);
 add("totals.sites",preservation.reduce((n,r)=>n+r.sites,0)===15);
 add("execution.no.new.invocations",packet.execution.new_invocations===0&&packet.execution.provider_replays===0);
 return {checks,findings:checks.filter(c=>!c.pass),preservation,evidence,accepted_import_cone:order.map(m=>providers.get(m)),import_order:order,import_edges:edges,counts:{checks:checks.length,findings:checks.filter(c=>!c.pass).length,headers:preservation.reduce((n,r)=>n+r.declaration_count,0),changed_bodies:preservation.reduce((n,r)=>n+r.changed_bodies.length,0),unchanged_bodies:preservation.reduce((n,r)=>n+r.unchanged_bodies,0),ordered_audits:preservation.reduce((n,r)=>n+r.ordered_audits.length,0),exact_edit_sites:preservation.reduce((n,r)=>n+r.sites,0),accepted_imports:order.length,import_edges:edges.length}};
}

