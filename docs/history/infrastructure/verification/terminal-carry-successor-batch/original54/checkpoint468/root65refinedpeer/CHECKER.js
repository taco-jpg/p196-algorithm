
const api=load("frontier65_refined_api"),prior=load("frontier65_nine_api");
const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const checks=[];const check=(name,ok)=>checks.push({name,ok:!!ok});
const previousSources=new Map(prior.whole_sources.map(x=>[x.module,x]));
const whole=new Map(api.whole_sources.map(x=>[x.module,x]));
const previousDecl=new Map([...prior.own_declarations,...prior.retained_defining_contracts].map(x=>[x.source_scoped_id,x]));
const authority=new Map([...load("registry941"),...load("native54_runtime_selection").subjects,...load("original57ElevenClosedIndex").subjects,...load("frontier61_sixth_api").subjects,...prior.subjects,...api.subjects].map(x=>[x.module,x]));
const cone=new Map(api.recursive_import_cone.map(x=>[x.module,x]));
for(const s of api.whole_sources){
 const p=previousSources.get(s.module);
 if(p)check("reuse exact whole "+s.module,pinEq(p.source,s.source)&&p.text===s.text&&eq(p.imports,s.imports));
 else{
  check("new whole identity "+s.module,H.gitBlobBytes(H.utf8Bytes(s.text))===s.source.git_blob&&H.byteLength(s.text)===s.source.bytes&&H.sha256Text(s.text)===s.source.sha256);
  check("new whole literal imports "+s.module,eq([...s.text.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/)),s.imports));
 }
}
for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
 const p=previousDecl.get(d.source_scoped_id);
 if(p)check("reuse exact contract "+d.source_scoped_id,pinEq(p.source,d.source)&&p.full===d.full&&p.type===d.type&&p.body===d.body&&p.full_sha256===d.full_sha256&&p.type_sha256===d.type_sha256&&p.body_sha256===d.body_sha256);
 else{
  const s=whole.get(d.module);
  check("new full contract "+d.source_scoped_id,pinEq(s?.source,d.source)&&s.text.slice(d.span.start_offset,d.span.end_offset).trim()===d.full.trim());
  check("new contract hashes "+d.source_scoped_id,H.sha256Text(d.full)===d.full_sha256&&H.sha256Text(d.type)===d.type_sha256&&H.sha256Text(d.body)===d.body_sha256);
 }
}
for(const s of api.recursive_import_cone){
 check("cone authority "+s.module,pinEq(authority.get(s.module)?.source,s.source)&&eq(authority.get(s.module)?.imports,s.imports));
 for(const im of s.imports)check("edge "+s.module+" -> "+im,cone.has(im)||api.sdk_imports.includes(im));
}
for(const b of [...api.direct_private_helper_bindings,...api.inherited_private_helper_bindings]){
 if(b.target){
  check("binding "+b.caller_module+"."+b.local_name,pinEq(whole.get(b.binding_module)?.source,b.binding_source)&&whole.get(b.binding_module).text.includes(b.full_binding));
  check("private target "+b.caller_module+"."+b.local_name,pinEq(whole.get(b.target.module)?.source,b.target.source)&&whole.get(b.target.module).text.includes(b.target.full));
 }else check("retained private "+b.subject_module+"."+b.local_alias,pinEq(whole.get(b.module)?.source,b.source)&&whole.get(b.module).text.includes(b.full));
}
for(const s of api.subjects){
 const raw=whole.get(s.module).text,prefix="W20ScalarT240.Terminal65SeventeenElevenTwelveNineRefined.";
 check("ordered full audit "+s.module,eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>prefix+x[1]),s.ordered_audits));
 check("no admissions "+s.module,!/\b(?:sorry|admit|axiom|native_decide)\b/.test(raw.replace(/^#print axioms.*$/gm,"")));
 check("outside consumed556 "+s.module,!load("consumption556").consumed_source_ids.includes(s.source.git_blob));
}
store("frontier65_refined_root_checks",checks);
text({checks:checks.length,failures:checks.filter(x=>!x.ok)});
