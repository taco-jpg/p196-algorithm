
const C=[];const ck=(name,pass)=>C.push({name,pass:!!pass});
const S=I.source,D=I.driver,mod="P196.OriginalMotifSixTwelveRightAlias";
ck("whole source identity",H.equal(H.textPin(S),I.pins.source));
ck("whole driver identity",H.equal(H.textPin(D),I.pins.driver));
ck("26 declarations",H.contractDeclarations(S).length===26);
ck("one public declaration",H.contractDeclarations(S).filter(x=>!x.private).length===1);
for(const d of I.declarations.declarations){
 ck("own declaration "+d.name,S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ck("own complete header "+d.name,S.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);
 ck("own declaration identity "+d.name,H.equal(H.textPin(d.full_declaration),d.declaration_identity));
 ck("own header identity "+d.name,H.equal(H.textPin(d.full_header),d.header_identity));
 ck("own UTF8 start "+d.name,H.textPin(S.slice(0,d.source_start_utf16)).bytes===d.source_start_byte);
 ck("own UTF8 end "+d.name,H.textPin(S.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);
}
const audits=[...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),da=[...D.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
ck("ordered source driver audits",H.equal(audits,da));ck("type audit equality",H.equal(audits,I.types.ordered_axiom_audits));
ck("one full public type",I.types.types.length===1&&[...D.matchAll(/^example : /gm)].length===1);
for(const t of I.types.types){
 ck("full public header",S.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type);
 ck("complete imported example",D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
 ck("literal full source-to-imported type",H.typeFromHeader(t.complete_source_type)===t.complete_imported_type);
 ck("complete imported type digest",H.equal(H.textPin(t.complete_imported_type),t.type_identity));
 ck("complete example digest",H.equal(H.textPin(t.complete_imported_example),t.example_identity));
 ck("explicit fully qualified theorem application",t.complete_imported_example.endsWith("@"+t.qualified_name));
}
ck("no source admission token",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(S)));
ck("no driver admission token",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(D)));
const N=new Map(I.closure.nodes.map(n=>[n.module,n])),pos=new Map(I.closure.topological_order.map((n,i)=>[n,i]));
ck("36 closure nodes",N.size===36);ck("35 qualified suppliers",I.closure.nodes.filter(n=>n.object).length===35);
ck("no pending parent",I.closure.counts.pending_parents===0);ck("own source unqualified",N.get(mod).object===null);
for(const n of I.closure.nodes){
 ck("whole closure source "+n.module,H.equal(H.textPin(n.full_source_utf8),n.source));
 const imports=[...n.full_source_utf8.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 ck("exact imports "+n.module,H.equal(imports,n.imports));
 for(const m of imports.filter(x=>x.startsWith("P196.")))ck("dependency order "+n.module+" -> "+m,pos.get(m)<pos.get(n.module));
 if(n.object){
  const at=I.authority.providers.findIndex(p=>p.module===n.module),p=I.authority.providers[at];
  ck("qualified source "+n.module,p&&H.equal(p.source,n.source));
  ck("qualified object "+n.module,p&&H.equal(p.object,n.object));
  ck("whole qualified scope "+n.module,p&&H.equal(p,n.qualification.complete_original_scope));
  ck("module qualification index "+n.module,H.equal(n.qualification.path,["providers",at]));
 }
}
for(const[kind,doc]of[["project",I.contracts],["SDK",I.SDK]]){
 const O=new Map(doc.whole_sources.map(o=>[o.module,o]));
 for(const o of O.values())ck("whole "+kind+" owner "+o.module,H.equal(H.textPin(o.full_source_utf8),o.source));
 for(const c of doc.contracts){
  const o=O.get(c.module);
  ck(kind+" exact declaration "+c.qualified_name,o&&o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  ck(kind+" complete header "+c.qualified_name,o&&o.full_source_utf8.slice(c.source_start_utf16,c.source_start_utf16+c.full_header.length)===c.full_header);
  ck(kind+" declaration digest "+c.qualified_name,H.equal(H.textPin(c.full_declaration),c.declaration_identity));
  ck(kind+" header digest "+c.qualified_name,H.equal(H.textPin(c.full_header),c.header_identity));
  ck(kind+" UTF8 start "+c.qualified_name,o&&H.textPin(o.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte);
  ck(kind+" UTF8 end "+c.qualified_name,o&&H.textPin(o.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
  if(kind==="project")ck("qualified used owner "+c.qualified_name,H.equal(c.current_qualification,N.get(c.module).qualification));
  else ck("complete SDK attributes "+c.qualified_name,!/@\[[^\]]*\]\s*$/.test(H.maskLean(o.full_source_utf8.slice(0,c.source_start_utf16))));
 }
}
ck("29 project contracts",I.contracts.contracts.length===29);ck("39 SDK contracts",I.SDK.contracts.length===39);
for(const o of I.SDK.default_import_route.whole_route_sources)ck("whole SDK availability route "+o.module,H.equal(H.textPin(o.full_source_utf8),o.source));
const donor=I.reuse.qualified_donor;
ck("whole qualified adapter donor",H.equal(H.textPin(donor.full_source_utf8),donor.source));
ck("exact qualified donor authority",H.equal(I.authority.providers[donor.path[1]],donor.complete_original_scope));
for(const r of I.reuse.adapters){
 ck("literal adapter donor "+r.name,donor.full_source_utf8.slice(...r.donor_extent)===r.whole_declaration);
 ck("literal adapter own "+r.name,S.slice(...r.source_extent)===r.whole_declaration);
 ck("literal adapter digest "+r.name,H.equal(H.textPin(r.whole_declaration),r.declaration_identity));
}
const f=I.reuse.reviewed_phase_fragment;
ck("reviewed phase donor source",H.equal(H.textPin(f.full_source_utf8),f.source));
ck("literal phase fragment donor",f.full_source_utf8.slice(...f.source_extent)===f.full_fragment);
ck("literal phase fragment own",S.slice(...f.own_extent)===f.full_fragment);
ck("source-only fragment status retained",f.status==="SOURCE_ONLY_REVIEWED_LITERAL_FRAGMENT_NO_COMPILED_CREDIT"&&f.imported===false);
ck("addition whole before",H.equal(H.textPin(I.addition.full_before_utf8),I.addition.before));
ck("addition whole after",H.equal(H.textPin(I.addition.full_after_utf8),I.addition.after));
ck("addition current source",I.addition.full_after_utf8===S);ck("addition current driver",I.addition.full_driver_utf8===D);
return{schema:"P196_SIX_TWELVE_RIGHT_ALIAS_COMPLETE_STATIC_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(c=>!c.pass),native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0};
