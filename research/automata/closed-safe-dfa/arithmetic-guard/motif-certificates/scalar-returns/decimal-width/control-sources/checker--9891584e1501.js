function checkOriginalMotifDecimalWidth(I,H) {
 const checks=[]; const ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=H.equal, pin=H.textPin, bytes=x=>H.utf8(x).length, D=I.documents, S=I.subject;
 ck("source whole identity",eq(pin(I.source),S.source)); ck("driver whole identity",eq(pin(I.driver),S.driver));
 ck("qualified-only import",/^import P196.OriginalMotifCarryCoefficient\n/.test(I.source));
 ck("source declaration count",H.contractDeclarations(I.source).length===2);
 ck("source code contains no escape placeholder",! /\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(I.source)));
 ck("driver examples count",(I.driver.match(/^example :/gm)||[]).length===2);
 for(const [k,d] of Object.entries(D)) ck(k+" complete document identity",eq(pin(JSON.stringify(d,null,2)+"\n"),I.document_pins[k]));
 for(const d of D.DECLARATIONS.declarations) {
  ck(d.name+" declaration slice",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck(d.name+" header prefix",d.full_declaration.startsWith(d.full_header));
  ck(d.name+" declaration identity",eq(pin(d.full_declaration),d.declaration_identity));
  ck(d.name+" header identity",eq(pin(d.full_header),d.header_identity));
  ck(d.name+" byte extent",bytes(I.source.slice(0,d.source_start_utf16))===d.source_start_byte && bytes(I.source.slice(0,d.source_end_utf16))===d.source_end_byte);
 }
 for(const t of D.TYPES.types){
  ck(t.name+" current provenance",eq(t.source,S.source));
  ck(t.name+" complete source header",I.source.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type);
  ck(t.name+" header byte extent",bytes(I.source.slice(0,t.source_start_utf16))===t.source_start_byte&&bytes(I.source.slice(0,t.source_end_utf16))===t.source_end_byte);
  ck(t.name+" imported example",I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
  ck(t.name+" full type identity",eq(pin(t.complete_imported_type),t.type_identity));
  ck(t.name+" example identity",eq(pin(t.complete_imported_example),t.example_identity));
  ck(t.name+" direct theorem binding",t.complete_imported_example.endsWith(t.qualified_name));
 }
 const audits=I.source.split("\n").filter(x=>x.startsWith("#print axioms"));
 ck("two ordered source audits",audits.length===2&&eq(audits,D.TYPES.ordered_axiom_audits));
 ck("literal driver audit order",eq(audits,I.driver.split("\n").filter(x=>x.startsWith("#print axioms"))));
 ck("whole driver record",D.TYPES.full_driver_utf8===I.driver);
 const project=new Map(D.CONTRACTS.whole_sources.map(o=>[o.module,o]));
 for(const o of project.values())ck(o.module+" whole project owner",eq(pin(o.full_source_utf8),o.source));
 for(const r of D.CONTRACTS.contracts){
  const o=project.get(r.module);ck(r.qualified_name+" public visibility",!r.private&&!r.full_header.startsWith("private "));
  ck(r.qualified_name+" exact owner",!!o&&eq(o.source,r.source));
  ck(r.qualified_name+" full declaration",!!o&&o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" full header",r.full_declaration.startsWith(r.full_header));
  ck(r.qualified_name+" complete identities",eq(pin(r.full_header),r.header_identity)&&eq(pin(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" byte extents",!!o&&bytes(o.full_source_utf8.slice(0,r.source_start_utf16))===r.source_start_byte&&bytes(o.full_source_utf8.slice(0,r.source_end_utf16))===r.source_end_byte);
  const q=r.current_qualification,p=I.providers.providers[q.provider_index];ck(r.qualified_name+" actual211 owner",q.path[0]==="providers"&&q.path[1]===q.provider_index&&p?.module===r.module&&eq(p.source,r.source)&&eq(p.object,q.object));
 }
 const official=new Map(D.SDK.whole_sources.map(o=>[o.module,o]));
 for(const o of official.values())ck(o.module+" whole official owner",eq(pin(o.full_source_utf8),o.source));
 for(const r of D.SDK.contracts){const o=official.get(r.module);
  ck(r.qualified_name+" official owner",!!o&&eq(o.source,r.source));
  ck(r.qualified_name+" exact declaration and attributes",!!o&&o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" exact header",r.full_declaration.startsWith(r.full_header));
  ck(r.qualified_name+" literal identities",eq(pin(r.full_header),r.header_identity)&&eq(pin(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" UTF8 extents",!!o&&bytes(o.full_source_utf8.slice(0,r.source_start_utf16))===r.source_start_byte&&bytes(o.full_source_utf8.slice(0,r.source_end_utf16))===r.source_end_byte);
 }
 for(const g of D.SDK.generated_declaration_bindings){const r=D.SDK.contracts[g.contract_index];ck(g.name+" exact generated owner index",!!r&&(r.name===g.owner||r.qualified_name===g.owner)&&eq(r.source,g.source)&&r.full_header===g.owner_header);}
 const nodes=new Map(D.CLOSURE.nodes.map(n=>[n.module,n])),order=D.CLOSURE.topological_order;
 for(const n of nodes.values()){ck(n.module+" closure whole source",eq(pin(n.full_source_utf8),n.source));
  const imports=n.full_source_utf8.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.replace(/^import\s+/,"").trim().split(/\s+/));
  ck(n.module+" literal imports",eq(imports,n.imports));
  for(const m of imports.filter(x=>x.startsWith("P196.")))ck(n.module+" -> "+m,nodes.has(m)&&order.indexOf(m)<order.indexOf(n.module));
  if(n.module!==S.module){const q=n.qualification,p=I.providers.providers[q.provider_index];ck(n.module+" qualified source object",p?.module===n.module&&eq(p.source,n.source)&&eq(p.object,n.object));}
 }
 ck("sixteen qualified imports, own only pending",D.CLOSURE.counts.qualified===16&&D.CLOSURE.counts.pending===0&&D.CLOSURE.nodes.length===17&&nodes.get(S.module).status==="SOURCE_ONLY_UNCOMPILED");
 for(const q of D.QUALIFICATION.bindings){const p=I.providers.providers[q.provider_index];ck(q.module+" full provider-row qualification",eq(q.provider,p)&&q.path[1]===q.provider_index&&eq(p.source,q.source)&&eq(p.object,q.object));}
 ck("actual211 provider identity",eq(pin(JSON.stringify(I.providers,null,2)+"\n"),I.authority.providers));
 ck("actual211 provider count",I.providers.providers.length===211);
 for(const r of D.REUSE.public_suppliers){const c=D.CONTRACTS.contracts[r.contract_index];ck(r.qualified_name+" public reuse",c?.qualified_name===r.qualified_name&&c.full_header===r.full_header&&eq(c.source,r.source));}
 ck("no private copied proofs",D.REUSE.private_copies.length===0);
 ck("whole source addition",D.ADDITION.before===""&&D.ADDITION.after===I.source);
 ck("source packet literal",D.SOURCE_PACKET.full_source_utf8===I.source&&D.SOURCE_PACKET.full_driver_utf8===I.driver);
 ck("phase scope retains current input",D.WORK.result==="decimalLength (V (a.word k)) = width (a.word k) + e.overflow");
 return {schema:"P196_STATIC_SOURCE_TYPE_API_CHECKS_V1",status:"STATIC_ONLY_NO_LEAN_EXECUTION",subject:S,comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),counts:{public_types:2,audits:2,qualified_suppliers:16,pending_imports:0},execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0}};
}