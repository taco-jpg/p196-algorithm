function checkHeadPeer(p,H,parse){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 ck("whole own source",pin(H.textPin(p.source.text),p.source.pin));
 ck("whole imported driver",pin(H.textPin(p.driver.text),p.driver.pin));
 ck("no escape declarations",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe|opaque)\b/m.test(p.source.text));
 const ds=parse(p.source.text,p.module,H);ck("all own declarations",eq(ds,p.declarations));ck("7 public theorem declarations",ds.length===7&&ds.every(x=>x.visibility==="public"&&x.kind==="theorem"));
 for(const d of ds){ck("own full span "+d.name,p.source.text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck("whole type example "+d.name,p.driver.text.includes("example : "+d.full_type+" :=\n  "+d.qualified_name));}
 ck("exact seven examples",[...p.driver.text.matchAll(/^example :/gm)].length===7);
 const audits=ds.map(x=>x.qualified_name);
 ck("exact source audits",eq([...p.source.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>p.module+"."+x[1]),audits));
 ck("exact driver audits",eq([...p.driver.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),audits));
 const mods=new Map(p.closure.modules.map(x=>[x.module,x]));
 ck("10 distinct sources",mods.size===10&&p.closure.modules.length===10);
 const cat=new Map([...p.cache.restored_rows,...p.adoption.accepted].map(x=>[x.module,x]));
 let actual=0,pending=0;
 for(const m of p.closure.modules){
  ck("whole source "+m.module,pin(H.textPin(m.source_text),m.source));
  ck("literal imports "+m.module,eq([...m.source_text.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),m.imports));
  for(const imp of m.imports)ck("closed edge "+m.module+" -> "+imp,imp==="Std"||mods.has(imp));
  if(m.module===p.module)continue;
  if(m.module===p.pending_module){pending++;ck("pending source remains unqualified",m.status==="SOURCE_COMPLETE_PEER_CLOSED_NATIVE_PENDING"&&!m.object);ck("exact pending source",pin(m.source,p.pending_source));continue;}
  actual++;const r=cat.get(m.module);ck("actual source/object "+m.module,pin(m.source,r?.source)&&pin(m.object,r?.object));
 }
 ck("9 actual providers, no pending dependency",actual===9&&pending===0);
 ck("23 complete direct contracts",p.contracts.length===23);
 for(const d of p.contracts){
  const m=mods.get(d.module);ck("contract source "+d.qualified_name,pin(d.source,m?.source));
  ck("contract whole declaration "+d.qualified_name,m?.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("contract whole header "+d.qualified_name,m?.source_text.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);
  ck("public full type "+d.qualified_name,d.visibility==="public"&&typeof d.full_type==="string"&&d.full_type.length>0);
  ck("contract declaration digest "+d.qualified_name,pin(H.textPin(d.full_declaration),d.declaration_identity)||pin(H.textPin(d.full_declaration+"\n"),d.declaration_identity));
  ck("contract header digest "+d.qualified_name,pin(H.textPin(d.full_header),d.header_identity)||pin(H.textPin(d.full_header+"\n"),d.header_identity));
  ck("contract qualification "+d.qualified_name,d.module===p.pending_module?d.provider_object===null:pin(d.provider_object,m?.object));
 }
 return{schema:"P196_HEAD_ONE_ROOT_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}

function checkHeadRepairPeer(p,H,parse){
 const base=checkHeadPeer(p,H,parse),checks=[...base.checks],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const v=p.inverse,old=parse(v.before.text,p.module,H),now=parse(v.after.text,p.module,H);
 ck("original source identity",H.textPin(v.before.text).git_blob===p.original.source.git_blob);
 ck("current source identity",H.textPin(v.after.text).git_blob===p.source.pin.git_blob&&v.after.text===p.source.text);
 ck("exact original diagnostic",v.original_stdout.text===p.original_stdout&&H.textPin(p.original_stdout).git_blob===v.original_stdout.git_blob);
 ck("three measured substitutions",v.substitutions.length===3);
 let forward=v.before.text;for(const e of [...v.substitutions].sort((a,b)=>b.old_start_utf16-a.old_start_utf16)){ck("old span "+e.old_start_utf16,v.before.text.slice(e.old_start_utf16,e.old_end_utf16)===e.before);forward=forward.slice(0,e.old_start_utf16)+e.after+forward.slice(e.old_end_utf16);}
 let reverse=v.after.text;for(const e of [...v.substitutions].sort((a,b)=>b.new_start_utf16-a.new_start_utf16)){ck("new span "+e.new_start_utf16,v.after.text.slice(e.new_start_utf16,e.new_end_utf16)===e.after);reverse=reverse.slice(0,e.new_start_utf16)+e.before+reverse.slice(e.new_end_utf16);}
 ck("whole forward inverse",forward===v.after.text);ck("whole reverse inverse",reverse===v.before.text);
 for(let i=0;i<old.length;i++){ck("literal public header "+old[i].name,old[i].full_header===now[i].full_header);if(old[i].name!=="ready_flat_pair_head_lower")ck("literal other body "+old[i].name,old[i].full_declaration===now[i].full_declaration);}
 ck("unchanged full driver",p.driver.text===p.original.full_driver);
 ck("prior source rejected, unadopted",p.original_result.status==="REJECTED"&&p.original_result.usable_fresh_object===false&&p.original_result.original.exit_code===1);
 return{schema:"P196_HEAD_BOUNDARY_MEASURED_REPAIR_ROOT_PEER_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,topics:8,source_execution:0,provider_execution:0};
}
