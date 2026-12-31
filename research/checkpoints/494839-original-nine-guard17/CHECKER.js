function checkInteriorRepair(p,H,parse){
 const ck=[],check=(name,pass)=>ck.push({name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const a=p.api,old=p.previous,s=a.subject.source_text,ds=parse(s,a.subject.module,H);
 check("source whole identity",pin(H.textPin(s),a.subject.source));
 check("one exact proof line",s.replace(p.after,p.before)===old.subject.source_text&&s.split(p.after).length===2);
 check("unchanged all public headers",eq(ds.map(x=>x.full_header.trimEnd()),old.own_declarations.map(x=>x.full_header.trimEnd())));
 check("whole parsed declarations",eq(ds,a.own_declarations));
 check("no forbidden proof escape",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe|opaque)\b/m.test(s));
 check("unchanged literal driver",eq(a.imported_type_driver,old.imported_type_driver));
 check("unchanged ordered audits",eq(a.ordered_audits,old.ordered_audits));
 const pub=ds.filter(x=>x.visibility==="public");
 check("exact public type count",pub.length===old.counts.public_types);
 check("exact imported examples",[...a.imported_type_driver.source_text.matchAll(/^example :/gm)].length===pub.length);
 for(const d of pub)check("full imported type "+d.name,a.imported_type_driver.source_text.includes("example : "+d.full_type+" :=\n  "+d.qualified_name));
 const audits=pub.filter(x=>x.kind==="theorem").map(x=>x.qualified_name);
 check("source audit commands",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>a.subject.module+"."+x[1]),audits));
 check("driver audit commands",eq([...a.imported_type_driver.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),audits));
 const mods=new Map(p.closure.modules.map(x=>[x.module,x])),cat=new Map([...p.cache.restored_rows,...p.adoption.accepted].map(x=>[x.module,x]));
 check("complete distinct closure",mods.size===old.counts.whole_sources&&p.closure.modules.length===mods.size);
 let actual=0,pending=0;
 for(const m of p.closure.modules){
  check("whole source "+m.module,pin(H.textPin(m.source_text),m.source));
  check("literal imports "+m.module,eq([...m.source_text.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),m.imports));
  for(const imp of m.imports)check("closed edge "+m.module+" -> "+imp,imp==="Std"||mods.has(imp));
  if(m.module===a.subject.module)continue;
  if(m.module===p.pending_module){pending++;check("exact pending repaired parent",pin(m.source,p.pending_pin)&&!m.object);continue;}
  actual++;const r=cat.get(m.module);check("actual source/object "+m.module,pin(m.source,r?.source)&&pin(m.object,r?.object));
 }
 check("exact actual suppliers",actual===p.expected_actual);check("expected pending count",pending===p.pending_count);
 for(const d of a.direct_defining_contracts){const m=mods.get(d.module);check("contract source "+d.qualified_name,pin(d.source,m?.source));check("contract full declaration "+d.qualified_name,m?.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);check("contract full header "+d.qualified_name,m?.source_text.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);check("public full type "+d.qualified_name,d.visibility==="public"&&typeof d.full_type==="string");check("contract object qualification "+d.qualified_name,d.module===p.pending_module?!d.provider_object:pin(d.provider_object,m?.object));}
 return{schema:"P196_INTERIOR_REPAIR_AUTHOR_CHECKS_V1",comparisons:ck.length,findings:ck.filter(x=>!x.pass),checks:ck};
}
