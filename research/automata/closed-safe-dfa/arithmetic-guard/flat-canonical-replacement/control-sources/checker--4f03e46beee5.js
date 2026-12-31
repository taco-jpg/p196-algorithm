function peerFlat(p,H){
 const checks=[];const check=(name,pass)=>checks.push({name,pass:!!pass});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const a=p.api,mods=new Map(p.closure.modules.map(x=>[x.module,x])),catalog=new Map([...p.cache.restored_rows,...p.adoption.accepted].map(x=>[x.module,x]));
 check("two exact subjects",a.subjects.length===2);
 check("39 modules unique",mods.size===39&&p.closure.modules.length===39);
 check("37 actual external providers",p.authority.external_providers.length===37);
 for(const m of p.closure.modules){
  check("whole source identity "+m.module,pin(H.textPin(m.source_text),m.source));
  check("literal module imports "+m.module,eq([...m.source_text.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),m.imports));
  for(const imp of m.imports)check("closed import "+m.module+" -> "+imp,imp==="Std"||mods.has(imp));
  if(!a.subjects.some(x=>x.module===m.module)){
   const r=catalog.get(m.module);check("actual source/object custody "+m.module,pin(m.source,r?.source)&&pin(m.object,r?.object));
  }
 }
 for(const v of p.authority.external_providers){const r=catalog.get(v.module);check("current provider source "+v.module,pin(v.source,r?.source));check("current provider object "+v.module,pin(v.object,r?.object));}
 for(const s of a.subjects){
  check("subject exact source "+s.module,pin(H.textPin(s.source_text),s.source));
  check("subject exact driver "+s.module,pin(H.textPin(s.driver_text),s.driver));
  check("source in whole closure "+s.module,mods.get(s.module)?.source_text===s.source_text);
  check("no proof escape "+s.module,!/(^|\s)(sorry|admit|axiom|native_decide|unsafe|opaque)\b/m.test(s.source_text));
  const starts=[...s.source_text.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_]+)/gm)];
  check("all source declarations "+s.module,eq(starts.map(x=>x[3]),s.own_declarations.map(x=>x.name)));
  for(const d of s.own_declarations){
   check("whole own declaration "+d.qualified_name,s.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   let k=d.kind==="theorem"?d.full_declaration.indexOf(" := by"):-1;if(k<0)k=d.full_declaration.indexOf(":=");
   check("independent complete header "+d.qualified_name,d.full_declaration.slice(0,k).trimEnd()===d.full_header);
   check("header identity "+d.qualified_name,pin(H.textPin(d.full_header),d.header_identity));
   check("declaration identity "+d.qualified_name,pin(H.textPin(d.full_declaration),d.declaration_identity));
  }
  const originalDriver=s.module.endsWith("FlatCanonicalReplacement")?p.inverse.old_text:s.driver_text;
  check("all public declaration rows "+s.module,eq(s.own_declarations.filter(x=>x.visibility==="public"),s.public_declarations));
  for(const d of s.public_declarations)check("complete driver example "+d.qualified_name,originalDriver.includes("example : "+d.full_type+" :=\n  "+d.qualified_name));
  check("complete example count "+s.module,[...s.driver_text.matchAll(/^example :/gm)].length===s.public_type_count);
  check("source ordered audit list "+s.module,eq([...s.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>s.module+"."+x[1]),s.ordered_audits));
  check("driver ordered audit list "+s.module,eq([...s.driver_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),s.ordered_audits));
 }
 for(const d of a.direct_defining_contracts){const m=mods.get(d.module);
  check("contract whole source "+d.qualified_name,pin(d.source,m?.source));
  check("contract actual declaration "+d.qualified_name,m?.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  check("contract full header "+d.qualified_name,m?.source_text.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);
  check("contract public "+d.qualified_name,d.visibility==="public"&&!d.full_declaration.startsWith("private "));
  check("contract header pin "+d.qualified_name,pin(H.textPin(d.full_header),d.header_identity));
  check("contract declaration pin "+d.qualified_name,pin(H.textPin(d.full_declaration),d.declaration_identity));
 }
 check("driver inverse old pin",pin(H.textPin(p.inverse.old_text),p.inverse.before));
 check("driver inverse new pin",pin(H.textPin(p.inverse.new_text),p.inverse.after));
 check("two layout regions",p.inverse.regions.length===2);
 let rebuilt=p.inverse.old_text;
 for(const r of [...p.inverse.regions].sort((a,b)=>b.source_start_utf16-a.source_start_utf16)){
  check("exact original region at offset",rebuilt.slice(r.source_start_utf16,r.source_start_utf16+r.before.length)===r.before);
  check("only one inserted semicolon",r.after===r.before.replace("\n",";\n"));
  rebuilt=rebuilt.slice(0,r.source_start_utf16)+r.after+rebuilt.slice(r.source_start_utf16+r.before.length);
 }
 check("whole driver forward inverse",rebuilt===p.inverse.new_text);
 check("current driver equals full inverse",a.subjects[1].driver_text===p.inverse.new_text);
 check("23 complete public types",a.subjects.reduce((n,s)=>n+s.public_type_count,0)===23);
 check("19 exact audits",a.subjects.reduce((n,s)=>n+s.ordered_audits.length,0)===19);
 return {schema:"P196_ROOT494839_FLAT_PAIR_INDEPENDENT_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
function checkFlatRepair(p,H){
 const r=peerFlat(p,H),check=(name,pass)=>r.checks.push({name,pass:!!pass});
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const v=p.repair,old=p.previous.subjects[0],cur=p.api.subjects[0];
 check("original failed source literal",v.before_source===old.source_text&&pin(H.textPin(v.before_source),v.original));
 check("successor whole source literal",v.after_source===cur.source_text&&pin(H.textPin(v.after_source),v.successor));
 check("exact eight measured spans",v.spans.length===8);
 let forward=v.before_source;for(const x of [...v.spans].sort((a,b)=>b.before_start_utf16-a.before_start_utf16)){check("old span "+x.label+" "+x.before_start_utf16,forward.slice(x.before_start_utf16,x.before_end_utf16)===x.before);forward=forward.slice(0,x.before_start_utf16)+x.after+forward.slice(x.before_end_utf16);}
 check("complete forward inverse",forward===v.after_source);
 let backward=v.after_source;for(const x of [...v.spans].sort((a,b)=>b.after_start_utf16-a.after_start_utf16)){check("new span "+x.label+" "+x.after_start_utf16,backward.slice(x.after_start_utf16,x.after_end_utf16)===x.after);backward=backward.slice(0,x.after_start_utf16)+x.before+backward.slice(x.after_end_utf16);}
 check("complete reverse inverse",backward===v.before_source);
 let changed=[];for(const d of cur.own_declarations){const before=old.own_declarations.find(x=>x.name===d.name);check("unchanged full header "+d.name,before?.full_header===d.full_header);if(before?.full_declaration!==d.full_declaration)changed.push(d.name);}
 check("only six measured declaration bodies",JSON.stringify(changed)===JSON.stringify(["double_ready_step","odd_ready_step","append_nines_residue","double_not_bad","odd_not_bad","boundary_not_bad"]));
 check("adapter whole source unchanged",p.api.subjects[1].source_text===p.previous.subjects[1].source_text&&pin(p.api.subjects[1].source,p.previous.subjects[1].source));
 check("both complete drivers unchanged",p.api.subjects.every((s,i)=>s.driver_text===p.previous.subjects[i].driver_text&&pin(s.driver,p.previous.subjects[i].driver)));
 check("exact measured stdout",p.api.measured_repair.original_stdout_text===p.stdout&&pin(p.api.measured_repair.original_stdout,p.stdoutPin));
 check("original rejected receipt",p.api.measured_repair.original_receipt_body.status==="REJECTED"&&p.api.measured_repair.original_receipt_body.exit_code===1&&p.api.measured_repair.original_receipt_body.adoptable_object===false);
 check("original batch retained",pin(p.api.measured_repair.original_batch,p.batchPin));
 r.schema="P196_ROOT_FLAT_MEASURED_REPAIR_WHOLE_PEER_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);return r;
}
