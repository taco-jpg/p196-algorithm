function checkNineInterior(p,H,parse){
 const checks=[];const ck=(name,ok,detail)=>{checks.push({name,ok:!!ok,detail});};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x; const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const {source,driver,closure,contracts,declarations,public_types,audits}=p;
 ck("exact source identity",same(H.textPin(source.text),source.pin),source.pin.git_blob);
 ck("exact driver identity",same(H.textPin(driver.text),driver.pin),driver.pin.git_blob);
 ck("no forbidden proof escape",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe|opaque)\b/m.test(source.text),"full new source");
 ck("automatic implicit arguments disabled",source.text.includes("set_option autoImplicit false"));
 ck("source imports only original eighteen interface",same([...source.text.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),["P196.OriginalArithmeticGuard.OriginalEighteenInterior"]));
 const parsed=parse(source.text,p.module,H);
 ck("complete own declaration records",same(parsed,declarations));
 ck("eleven public declarations",public_types.length===11);
 ck("eight theorem audits",audits.length===8);
 ck("all public types retained",same(public_types,parsed.filter(x=>x.visibility==="public").map(x=>({qualified_name:x.qualified_name,full_header:x.full_header,full_type:x.full_type}))));
 for(const d of parsed){
  ck("full header "+d.name,source.text.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);
  ck("full declaration "+d.name,source.text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("header pin "+d.name,same(H.textPin(d.full_header),d.header_identity));
  ck("declaration pin "+d.name,same(H.textPin(d.full_declaration),d.declaration_identity));
 }
 for(const t of public_types)ck("complete imported example "+t.qualified_name,driver.text.includes("example : "+t.full_type+" :=\n  "+t.qualified_name));
 ck("driver example count",[...driver.text.matchAll(/^example :/gm)].length===public_types.length);
 ck("exact source audit order",same([...source.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>p.module+"."+x[1]),audits));
 ck("exact driver audit order",same([...driver.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),audits));
 const mods=new Map(closure.modules.map(x=>[x.module,x]));
 ck("unique complete modules",mods.size===17&&mods.size===closure.modules.length);
 for(const m of closure.modules){
  ck("whole source pin "+m.module,same(H.textPin(m.source_text),m.source));
  ck("literal imports "+m.module,same([...m.source_text.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),m.imports));
  for(const imp of m.imports)ck("import closure "+m.module+" -> "+imp,imp==="Std"||mods.has(imp));
  ck("qualification "+m.module,m.module===p.module?m.current_status==="OWN_SOURCE_PENDING_NATIVE"&&m.object===null:m.module.endsWith("OriginalEighteenInterior")?m.current_status==="SOURCE_COMPLETE_PENDING_NATIVE"&&m.object===null:!!m.object);
 }
 for(const d of contracts){
  const m=mods.get(d.module);ck("contract supplier "+d.qualified_name,!!m);
  if(!m)continue;
  ck("contract source identity "+d.qualified_name,same(m.source,d.source));
  ck("full defining declaration "+d.qualified_name,m.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("full defining header "+d.qualified_name,m.source_text.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);
  ck("public defining declaration "+d.qualified_name,d.visibility==="public"&&!d.full_declaration.startsWith("private "));
  ck("defining header identity "+d.qualified_name,same(H.textPin(d.full_header),d.header_identity));
  ck("defining declaration identity "+d.qualified_name,same(H.textPin(d.full_declaration),d.declaration_identity));
 }
 return {schema:"P196_ORIGINAL_NINE_INTERIOR_AUTHOR_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks};
}
