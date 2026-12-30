
const api=load("frontier61_sixth_api"), ix=load("frontier61_sixth_index");
const checks=[]; const check=(name,ok)=>checks.push({name,ok:!!ok});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinEqual=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const whole=new Map(api.whole_sources.map(x=>[x.module,x]));
const cone=new Map(api.recursive_import_cone.map(x=>[x.module,x]));
const registry=new Map(load("registry934").map(x=>[x.module,x]));
const native=new Map(load("native54_runtime_selection").subjects.map(x=>[x.module,x]));
const eleven=new Map(load("original57ElevenClosedIndex").subjects.map(x=>[x.module,x]));
const own=new Map(api.subjects.map(x=>[x.module,x]));
check("own subjects exact",eq(api.subjects,ix.subjects));
check("whole sources unique",whole.size===api.whole_sources.length);
check("cone unique",cone.size===api.recursive_import_cone.length);
for(const s of api.whole_sources){
 check("whole hash "+s.module,H.gitBlobBytes(H.utf8Bytes(s.text))===s.source.git_blob&&H.byteLength(s.text)===s.source.bytes&&H.sha256Text(s.text)===s.source.sha256);
 check("whole cone pin "+s.module,pinEqual(s.source,cone.get(s.module)?.source));
 const imports=[...s.text.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 check("literal imports "+s.module,eq(imports,s.imports));
}
for(const s of api.recursive_import_cone){
 const authority=registry.get(s.module)||native.get(s.module)||eleven.get(s.module)||own.get(s.module);
 check("authority "+s.module,pinEqual(s.source,authority?.source));
 check("authority imports "+s.module,eq(s.imports,authority?.imports));
 for(const im of s.imports)check("import edge "+s.module+" -> "+im,cone.has(im)||api.sdk_imports.includes(im));
}
for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
 const src=whole.get(d.module);
 check("contract source "+d.source_scoped_id,pinEqual(d.source,src?.source));
 check("contract span "+d.source_scoped_id,!!src&&src.text.slice(d.span.start_offset,d.span.end_offset).trim()===d.full.trim());
 check("full hash "+d.source_scoped_id,H.sha256Text(d.full)===d.full_sha256);
 check("type hash "+d.source_scoped_id,H.sha256Text(d.type)===d.type_sha256);
 check("body hash "+d.source_scoped_id,H.sha256Text(d.body)===d.body_sha256);
}
for(const b of [...api.direct_private_helper_bindings,...api.inherited_private_helper_bindings]){
 if(b.target){
  check("alias binding "+b.caller_module+"."+b.local_name,
   pinEqual(whole.get(b.binding_module)?.source,b.binding_source)&&whole.get(b.binding_module).text.includes(b.full_binding));
  check("alias target "+b.caller_module+"."+b.local_name,
   pinEqual(whole.get(b.target.module)?.source,b.target.source)&&whole.get(b.target.module).text.includes(b.target.full));
 }else{
  check("inherited full private target "+b.subject_module+"."+b.local_alias,
   pinEqual(whole.get(b.module)?.source,b.source)&&whole.get(b.module).text.includes(b.full));
 }
}
for(const s of api.subjects){
 const raw=whole.get(s.module).text;
 const prefix="W20ScalarT240.Terminal61EightTwelveFourteenThirteenSixth.";
 check("ordered audit "+s.module,eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>prefix+x[1]),s.ordered_audits));
 check("no admissions "+s.module,!/\b(?:sorry|admit|axiom|native_decide)\b/.test(raw.replace(/^#print axioms.*$/gm,"")));
}
store("frontier61_sixth_root_full_checks",checks);
text({checks:checks.length,failures:checks.filter(x=>!x.ok)});
