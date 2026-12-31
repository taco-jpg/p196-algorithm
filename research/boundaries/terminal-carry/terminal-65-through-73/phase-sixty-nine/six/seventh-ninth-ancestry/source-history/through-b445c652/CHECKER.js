function checkSixNinth(api,H) {
 const checks=[];const add=(name,ok,detail)=>checks.push({name,ok:!!ok,detail});
 const ownByName=new Map(api.own_declarations.map(x=>[x.module+"::"+x.name,x]));
 for(const s of api.subjects) {
  add("subject pin "+s.module,H.equal(H.textPin(s.full_source),s.source));
  add("imports "+s.module,H.equal([...s.full_source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),s.imports));
  add("audit list "+s.module,H.equal([...s.full_source.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1]),s.audits));
  add("no proof holes "+s.module,!/\b(sorry|admit|axiom|native_decide)\b/.test(s.full_source));
  for(const audit of s.audits)add("audit owns declaration "+audit,ownByName.has(s.module+"::"+audit));
 }
 for(const s of api.whole_sources)add("whole pin "+s.module,H.equal(H.textPin(s.full_source),s.source));
 const all=[...api.own_declarations,...api.retained_defining_contracts];
 for(const d of all) {
  const s=api.whole_sources.find(x=>x.module===d.module&&x.source.git_blob===d.source.git_blob);
  add("declaration body "+d.qualified_name,!!s&&s.full_source.includes(d.full_declaration));
  const h=H.textPin(d.full_declaration);add("declaration identity "+d.qualified_name,h.git_blob===d.declaration_identity.git_blob&&h.bytes===d.declaration_identity.bytes&&h.sha256===d.declaration_identity.sha256);
 }
 const names=api.witnesses.current.map(x=>x.name);
 add("105 prior witnesses",names.length===105&&H.equal(api.witnesses.current,api.witnesses.prior));
 add("current import nodes unique",api.current_boundary.nodes.length===new Set(api.current_boundary.nodes.map(x=>x.module)).size);
 add("no missing imports",api.current_boundary.missing.length===0);add("no cycles",api.current_boundary.cycles.length===0);
 for(const a of api.direct_private_helper_bindings){add("alias target "+a.alias,!!a.target_declaration&&a.target_declaration.name===a.target_name);add("alias body "+a.alias,api.whole_sources.some(x=>x.module===a.binding_module&&x.full_source.includes(a.full_binding)));add("local alias "+a.alias,!!a.local_declaration&&a.local_declaration.full_declaration.includes(a.alias));}
 return {checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok),scope:"STATIC_SOURCE_AND_DECLARATION_COMPARISON_NOT_LEAN_EXECUTION"};
}
