function checkOriginalMotifScalarSingleStockCaps(I,H) {
 const checks=[];const ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=H.equal,pin=H.textPin,bytes=x=>H.utf8(x).length,D=I.documents,S=I.subject;
 const sourceDecls=H.contractDeclarations(I.source);
 ck("whole source identity",eq(pin(I.source),S.source));
 ck("whole imported driver identity",eq(pin(I.driver),S.driver));
 ck("literal two imports",I.source.startsWith("import P196.OriginalMotifScalarSingleStockDigits\nimport P196.OriginalMotifDecimalWidth\n"));
 ck("eight declarations",sourceDecls.length===8&&D.DECLARATIONS.declarations.length===8);
 ck("six new private helpers",D.DECLARATIONS.declarations.filter(d=>d.private).length===6);
 ck("two complete driver examples",(I.driver.match(/^example :/gm)||[]).length===2);
 ck("ordinary proof source",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(I.source)));
 for(const [k,d] of Object.entries(D))ck(k+" complete document identity",eq(pin(JSON.stringify(d,null,2)+"\n"),I.document_pins[k]));
 for(const d of D.DECLARATIONS.declarations){
  ck(d.name+" current source provenance",eq(d.source,S.source));
  ck(d.name+" full declaration slice",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck(d.name+" complete header prefix",d.full_declaration.startsWith(d.full_header));
  ck(d.name+" full declaration identity",eq(pin(d.full_declaration),d.declaration_identity));
  ck(d.name+" full header identity",eq(pin(d.full_header),d.header_identity));
  ck(d.name+" source UTF8 extents",bytes(I.source.slice(0,d.source_start_utf16))===d.source_start_byte&&bytes(I.source.slice(0,d.source_end_utf16))===d.source_end_byte);
  if(d.private)ck(d.name+" generic private declaration literal",sourceDecls.some(x=>x.name===d.name&&x.full_header===d.full_header&&x.full_declaration===d.full_declaration));
 }
 ck("both public let-header projections",D.HEADER_PROJECTION.presentations.length===2);
 for(const p of D.HEADER_PROJECTION.presentations){
  const d=D.DECLARATIONS.declarations.find(x=>x.name===p.name),t=D.TYPES.types.find(x=>x.name===p.name),g=sourceDecls.find(x=>x.name===p.name);
  const stop=I.source.indexOf(" := by\n",p.source_start_utf16),header=I.source.slice(p.source_start_utf16,stop);
  ck(p.name+" explicit final proof delimiter",stop===p.proof_delimiter_utf16&&stop<d.source_end_utf16);
  ck(p.name+" independent complete let header",header===p.complete_literal_header&&header===d.full_header&&header===t.complete_source_type);
  ck(p.name+" historical generic projection literal",g?.full_header===p.original_generic_header);
  ck(p.name+" generic truncation retained visibly",p.complete_literal_header.length>p.original_generic_header.length&&p.complete_literal_header.includes("let "));
  ck(p.name+" native gate and source unchanged",p.source_unchanged===true&&p.native_type_gate_changed===false);
  ck(p.name+" complete header pin",eq(pin(header),p.header_identity));
 }
 for(const t of D.TYPES.types){
  ck(t.name+" current source pin",eq(t.source,S.source));
  ck(t.name+" source header complete extent",I.source.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type);
  ck(t.name+" source header UTF8 extent",bytes(I.source.slice(0,t.source_start_utf16))===t.source_start_byte&&bytes(I.source.slice(0,t.source_end_utf16))===t.source_end_byte);
  ck(t.name+" full forall presentation",H.typeFromHeader(t.complete_source_type)===t.complete_imported_type);
  ck(t.name+" complete example slice",I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
  ck(t.name+" literal complete example assembly",t.complete_imported_example==="example : "+t.complete_imported_type+" :=\n  "+t.qualified_name);
  ck(t.name+" full type identity",eq(pin(t.complete_imported_type),t.type_identity));
  ck(t.name+" example identity",eq(pin(t.complete_imported_example),t.example_identity));
 }
 const audits=I.source.split("\n").filter(x=>x.startsWith("#print axioms"));
 ck("two complete ordered source audits",audits.length===2&&eq(audits,D.TYPES.ordered_axiom_audits)&&eq(audits,D.TYPES.source_axiom_commands));
 ck("same ordered complete driver audits",eq(audits,I.driver.split("\n").filter(x=>x.startsWith("#print axioms"))));
 ck("full driver packet literal",D.TYPES.full_driver_utf8===I.driver);
 const parents=new Map(I.parents.map(p=>[p.binding.module,p]));
 for(const p of parents.values()){
  const b=p.binding;ck(b.module+" whole parent API identity",eq(pin(JSON.stringify(p.API,null,2)+"\n"),b.API));
  ck(b.module+" whole parent peer identity",eq(pin(JSON.stringify(p.peer,null,2)+"\n"),b.peer));
  ck(b.module+" whole parent closure identity",eq(pin(JSON.stringify(p.closure,null,2)+"\n"),b.closure));
  ck(b.module+" parent API source driver",eq(p.API.subject.source,b.source)&&eq(p.API.subject.driver,b.driver));
  ck(b.module+" parent complete source identity",eq(pin(p.API.subject.full_source_utf8),b.source));
  ck(b.module+" closed current parent peer",p.peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&p.peer.findings.length===0);
  ck(b.module+" stable peer subject",eq(p.peer.subject.source,b.source)&&eq(p.peer.subject.driver,b.driver)&&eq(p.peer.subject.API,b.API));
 }
 const project=new Map(D.CONTRACTS.whole_sources.map(o=>[o.module,o]));
 ck("sixteen complete public project contracts",D.CONTRACTS.contracts.length===16&&project.size===9);
 for(const o of project.values())ck(o.module+" whole project owner",eq(pin(o.full_source_utf8),o.source));
 for(const r of D.CONTRACTS.contracts){
  const o=project.get(r.module),q=r.current_qualification;
  ck(r.qualified_name+" exported visibility",!r.private&&["public","PUBLIC_IMPORTED"].includes(r.visibility)&&!r.full_header.startsWith("private "));
  ck(r.qualified_name+" exact whole owner",!!o&&eq(o.source,r.source));
  ck(r.qualified_name+" whole declaration slice",!!o&&o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" full header prefix",r.full_declaration.startsWith(r.full_header));
  ck(r.qualified_name+" header and declaration identities",eq(pin(r.full_header),r.header_identity)&&eq(pin(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" UTF8 extents",!!o&&bytes(o.full_source_utf8.slice(0,r.source_start_utf16))===r.source_start_byte&&bytes(o.full_source_utf8.slice(0,r.source_end_utf16))===r.source_end_byte);
  if(q.pending_owner){const p=parents.get(r.module);
   ck(r.qualified_name+" exact pending source owner",!!p&&eq(p.binding,q.pending_owner)&&eq(p.binding.source,r.source));
   ck(r.qualified_name+" complete parent public type",!!p&&p.API.public_types.some(t=>t.qualified_name===r.qualified_name&&(t.complete_source_type===r.full_header||t.complete_imported_type===H.typeFromHeader(r.full_header))));
  }else{const p=I.providers.providers[q.provider_index];
   ck(r.qualified_name+" exact actual211 owner locator",q.path[0]==="providers"&&q.path[1]===q.provider_index&&p?.module===r.module&&eq(p.source,r.source)&&eq(p.object,q.object));
  }
 }
 ck("no private coreCenter direct contract",!D.CONTRACTS.contracts.some(r=>r.name==="coreCenter"));
 const sdk=new Map(D.SDK.whole_sources.map(o=>[o.module,o]));
 ck("complete official SDK count",D.SDK.contracts.length===36&&sdk.size===8);
 for(const o of sdk.values())ck(o.module+" full official source identity",eq(pin(o.full_source_utf8),o.source));
 for(const r of D.SDK.contracts){const o=sdk.get(r.module);
  ck(r.qualified_name+" official owner",!!o&&eq(o.source,r.source)&&o.official_url.replace("https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/","https://github.com/leanprover/lean4/blob/v4.19.0/")===r.official_url.replace("https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/","https://github.com/leanprover/lean4/blob/v4.19.0/"));
  ck(r.qualified_name+" whole declaration and attributes",!!o&&o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" full header prefix",r.full_declaration.startsWith(r.full_header));
  ck(r.qualified_name+" exact header declaration identities",eq(pin(r.full_header),r.header_identity)&&eq(pin(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" UTF8 extents",!!o&&bytes(o.full_source_utf8.slice(0,r.source_start_utf16))===r.source_start_byte&&bytes(o.full_source_utf8.slice(0,r.source_end_utf16))===r.source_end_byte);
 }
 for(const g of D.SDK.generated_declaration_bindings){const r=D.SDK.contracts[g.contract_index];
  ck(g.name+" generated owner current index",!!r&&(r.name===g.owner||r.qualified_name===g.owner)&&eq(r.source,g.source)&&r.full_header===g.owner_header);
 }
 const nodes=new Map(D.CLOSURE.nodes.map(n=>[n.module,n])),order=D.CLOSURE.topological_order;
 ck("all closure modules unique",nodes.size===45&&order.length===45&&new Set(order).size===45);
 for(const n of nodes.values()){
  ck(n.module+" complete closure source",eq(pin(n.full_source_utf8),n.source));
  const im=n.full_source_utf8.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.replace(/^import\s+/,"").trim().split(/\s+/));
  ck(n.module+" literal original imports",eq(im,n.imports));
  for(const m of im.filter(x=>x.startsWith("P196.")))ck(n.module+" -> "+m,nodes.has(m)&&order.indexOf(m)<order.indexOf(n.module));
  if(n.module===S.module){ck("own source-only closure row",n.status==="SOURCE_ONLY_UNCOMPILED"&&n.object===null&&eq(n.source,S.source));}
  else if(n.qualification?.pending_owner){const p=parents.get(n.module);
   ck(n.module+" pending exact parent binding",!!p&&eq(p.binding,n.qualification.pending_owner)&&eq(p.binding.source,n.source)&&n.object===null);
  }else{const q=n.qualification,p=I.providers.providers[q.provider_index];
   ck(n.module+" exact actual211 source object",q.path[0]==="providers"&&q.path[1]===q.provider_index&&p?.module===n.module&&eq(p.source,n.source)&&eq(p.object,n.object)&&eq(q.authority,I.authority.providers));
  }
 }
 ck("41 qualified and three reviewed pending imports",D.CLOSURE.counts.qualified===41&&D.CLOSURE.counts.pending===3&&D.CLOSURE.counts.own===1);
 for(const q of D.QUALIFICATION.bindings){const p=I.providers.providers[q.provider_index];
  ck(q.module+" full literal actual211 provider row",eq(q.provider,p)&&q.path[0]==="providers"&&q.path[1]===q.provider_index&&p?.module===q.module&&eq(p.source,q.source)&&eq(p.object,q.object));
 }
 ck("full authority provider identity",eq(pin(JSON.stringify(I.providers,null,2)+"\n"),I.authority.providers));
 ck("exact actual211 count",I.providers.providers.length===211);
 ck("all pending qualifications explicit",D.QUALIFICATION.pending.length===3&&eq(D.QUALIFICATION.pending,I.parents.map(p=>p.binding)));
 for(const r of D.REUSE.public_suppliers){const c=D.CONTRACTS.contracts[r.contract_index];
  ck(r.qualified_name+" exact public reuse contract",c?.qualified_name===r.qualified_name&&c.full_header===r.full_header&&eq(c.source,r.source)&&eq(c.current_qualification,r.current_qualification));
 }
 ck("no copied private proof",D.REUSE.private_copies.length===0&&D.REUSE.counts.new_private_arithmetic_helpers===6);
 ck("whole fresh source addition",D.ADDITION.before===""&&D.ADDITION.after===I.source);
 ck("source packet complete source driver",D.SOURCE_PACKET.full_source_utf8===I.source&&D.SOURCE_PACKET.full_driver_utf8===I.driver);
 ck("current input width retained",D.WORK.results.width==="W=N+1 and S<=W");
 ck("q6 exact endpoint interval",D.WORK.results.q6==="x/B=67 and y%100=56; 6H<9x; 3B<=9x-6H<12B");
 ck("q12 exact endpoint interval",D.WORK.results.q12==="x/B=32 and y%100=43; 9x<3H; 3B<3H-9x<=12B");
 ck("no cap-cycle or external-search claim",D.WORK.full_cycle_exclusion===false&&D.WORK.external_all_S_search===false);
 return {schema:"P196_STATIC_SOURCE_TYPE_API_CHECKS_V1",status:"STATIC_ONLY_NO_LEAN_EXECUTION",subject:S,comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),counts:{declarations:8,public_types:2,audits:2,qualified_suppliers:41,pending_imports:3},execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,grid_evaluations:0}};
}