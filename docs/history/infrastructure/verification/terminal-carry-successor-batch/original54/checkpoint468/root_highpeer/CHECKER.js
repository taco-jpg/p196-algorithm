
const api=load("high_fifth_api"),checks=[];
const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
const samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const checked=(name,ok)=>checks.push({name,ok:!!ok});
const pinOf=s=>({git_blob:H.gitBlobBytes(H.utf8Bytes(s)),bytes:H.byteLength(s),sha256:H.sha256Text(s)});
const whole=new Map(api.whole_sources.map(x=>[x.module,x]));
const low=[
{module:"P196.W20ScalarT240.Terminal5TenSixLowFifthAlgebra",source:load("root_low_fifth_pure_pin"),imports:[...load("root_low_fifth_pure_raw").matchAll(/^import (.+)$/gm)].map(x=>x[1])},
{module:"P196.W20ScalarT240.Terminal5TenSixLowFifthActual",source:load("root_low_fifth_actual_pin"),imports:[...load("root_low_fifth_actual_raw").matchAll(/^import (.+)$/gm)].map(x=>x[1])}
];
const authority=new Map([...load("registry941"),...load("native54_runtime_selection").subjects,...low,...load("high_fifth_index").subjects].map(x=>[x.module,x]));
for(const s of api.whole_sources){
 checked("whole source "+s.module,samePin(pinOf(s.full_source),s.source));
 checked("whole source authority "+s.module,samePin(authority.get(s.module)?.source,s.source));
 checked("literal imports "+s.module,eq([...s.full_source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),s.imports)&&eq(authority.get(s.module)?.imports,s.imports));
}
for(const s of api.accepted_external_import_boundary){
 const r=load("registry941").find(x=>x.module===s.module);checked("exact accepted provider "+s.module,eq(r,s));
}
for(const s of api.pending_dependencies)checked("exact pending source "+s.module,samePin(authority.get(s.module)?.source,s.source)&&eq(authority.get(s.module)?.imports,s.imports));
const edgeSet=new Set(api.import_edges.map(x=>x.from+"->"+x.to));
for(const s of [...api.subjects,...api.pending_dependencies,...api.accepted_external_import_boundary])for(const im of s.imports){
 checked("full recursive edge "+s.module+"->"+im,edgeSet.has(s.module+"->"+im)&&(authority.has(im)||api.sdk_imports.includes(im)));
}
const ownUnits=[];
for(const s of api.subjects){
 const raw=whole.get(s.module).full_source,markers=[...raw.matchAll(/^(?:(?:private|protected|noncomputable|unsafe)\s+)?(def|abbrev|theorem|structure)\s+([^\s(]+)/gm)];
 checked("own declaration count "+s.module,markers.length===s.declarations.length);
 for(let i=0;i<markers.length;i++){
  const m=markers[i],end=i+1<markers.length?markers[i+1].index:raw.indexOf("#print axioms",m.index);
  const chunk=raw.slice(m.index,end),d=s.declarations.find(d=>d.name===m[2]);
  const variants=[chunk,chunk.trim(),chunk.trimEnd(),chunk.trimEnd()+"\n"];
  const exact=d&&variants.find(x=>samePin(pinOf(x),d.declaration_identity));
  checked("complete own declaration "+s.module+"."+m[2],!!exact&&exact.startsWith(d.full_type));
  if(exact)ownUnits.push({module:s.module,name:d.name,source:s.source,full_declaration:exact,full_type:d.full_type,identity:d.declaration_identity});
 }
 checked("own ordered audits "+s.module,eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>"W20ScalarT240.Terminal5TenSixHighFifth."+x[1]),s.ordered_audits));
 checked("own no admissions "+s.module,!/\b(?:sorry|admit|axiom|native_decide)\b/.test(raw));
 checked("own outside consumed556 "+s.module,!load("consumption556").consumed_source_ids.includes(s.source.git_blob));
}
for(const d of api.called_declarations){
 const s=whole.get(d.module);
 checked("called complete contract "+d.qualified_name,samePin(s?.source,d.source)&&s.full_source.includes(d.full_declaration)&&d.full_declaration.startsWith(d.full_type)&&samePin(pinOf(d.full_declaration),d.declaration_identity));
}
for(const b of api.inherited_private_bindings){
 const s=whole.get(b.binding_module),t=whole.get(b.target.module);
 checked("private alias carrier "+b.alias,samePin(s?.source,b.binding_source)&&s.full_source.includes(b.full_binding));
 checked("private alias defining target "+b.alias,samePin(t?.source,b.target.source)&&t.full_source.includes(b.target.full_declaration));
}
for(const b of api.open_public_bindings)checked("public short-name defining owner "+b.short_name,api.called_declarations.some(d=>d.qualified_name===b.qualified_name&&samePin(d.source,b.source)));
store("high_fifth_root_checks",checks);store("high_fifth_root_own_units",ownUnits);
return {checks:checks.length,ownUnits:ownUnits.length,failures:checks.filter(x=>!x.ok)};
