function checkEven(p,H,parse){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 ck("source identity",pin(H.textPin(p.source.text),p.source.pin));
 ck("driver identity",pin(H.textPin(p.driver.text),p.driver.pin));
 ck("no forbidden escape",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe|opaque)\b/m.test(p.source.text));
 const ds=parse(p.source.text,p.module,H);
 ck("whole own declarations",eq(ds,p.declarations));ck("17 declarations",ds.length===17);
 for(const d of ds){ck("own full declaration "+d.name,p.source.text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck("own full header "+d.name,p.source.text.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);}
 const pub=ds.filter(d=>d.visibility==="public");ck("16 public types",pub.length===16);
 for(const d of pub)ck("complete example "+d.name,p.driver.text.includes("example : "+d.full_type+" :=\n  "+d.qualified_name));
 ck("exact example count",[...p.driver.text.matchAll(/^example :/gm)].length===16);
 const audits=ds.filter(d=>d.visibility==="public"&&d.kind==="theorem").map(d=>d.qualified_name);
 ck("13 source audits",audits.length===13&&eq([...p.source.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>p.module+"."+x[1]),audits));
 ck("13 driver audits",eq([...p.driver.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),audits));
 const mods=new Map(p.closure.modules.map(x=>[x.module,x]));ck("39 distinct whole modules",mods.size===39&&p.closure.modules.length===39);
 const catalogue=new Map([...p.cache.restored_rows,...p.adoption.accepted].map(x=>[x.module,x]));
 for(const m of p.closure.modules){ck("whole source "+m.module,pin(H.textPin(m.source_text),m.source));ck("literal imports "+m.module,eq([...m.source_text.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),m.imports));for(const imp of m.imports)ck("closed import "+m.module+" -> "+imp,imp==="Std"||mods.has(imp));
  if(m.module!==p.module){const r=catalogue.get(m.module);ck("actual supplier "+m.module,pin(m.source,r?.source)&&pin(m.object,r?.object));}}
 for(const d of p.contracts){const m=mods.get(d.module);ck("contract source "+d.qualified_name,pin(m?.source,d.source));ck("contract complete declaration "+d.qualified_name,m?.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck("contract complete header "+d.qualified_name,m?.source_text.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);ck("public contract "+d.qualified_name,d.visibility==="public");ck("contract declaration identity "+d.qualified_name,pin(H.textPin(d.full_declaration),d.declaration_identity)||pin(H.textPin(d.full_declaration+"\n"),d.declaration_identity));ck("contract header identity "+d.qualified_name,pin(H.textPin(d.full_header),d.header_identity)||pin(H.textPin(d.full_header+"\n"),d.header_identity));ck("contract actual object "+d.qualified_name,pin(d.provider_object,m?.object));}
 return{schema:"P196_EVEN_BINARY_AUTHOR_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}