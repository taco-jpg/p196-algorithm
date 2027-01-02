function checkTwoPrefix(I,H) {
  if(I.input_format==="COMPLETE_COMPONENT_INVERSE_AND_AUTHORITY_RAW_V1"){
    const N={subject:I.subject,authority:I.authority,authority_raw:I.authority_raw,providers:JSON.parse(I.authority_raw.providers),official_SDK_boundary_raw:I.official_SDK_boundary_raw,official_SDK_boundary:JSON.parse(I.official_SDK_boundary_raw),document_pins:I.document_pins,source_inverse:I.source_inverse,metadata_inverse:I.metadata_inverse,documents:[]};
    const keys={DECLARATIONS:"declarations",TYPES:"types",CONTRACTS:"contracts",SDK:"sdk",CLOSURE:"closure",REUSE:"reuse",ADDITION:"addition",SOURCE_PACKET:"packet",QUALIFICATION:"qualification"};
    for(const p of I.metadata_inverse.pairs){const key=keys[p.key];N[key]=JSON.parse(p.after.full_utf8);N.documents.push({key:p.key,input_key:key,pin:p.after.pin,full_utf8:p.after.full_utf8});}
    N.documents.push({key:"SOURCE_INVERSE",input_key:"source_inverse",pin:I.document_pins.SOURCE_INVERSE,full_utf8:JSON.stringify(I.source_inverse,null,2)+"\n"});
    N.source=N.declarations.full_source_utf8;N.driver=N.types.full_driver_utf8;I=N;
  }
  const checks=[],findings=[];
  const add=(name,ok,detail)=>{const r={name,ok:!!ok};if(!ok&&detail!==undefined)r.detail=detail;checks.push(r);if(!ok)findings.push(r);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const text=(name,raw,p)=>add(name,pin(H.textPin(raw),p));
  const source=I.source,driver=I.driver,mod=I.subject.module;
  text("whole subject source",source,I.subject.source);
  text("whole imported driver",driver,I.subject.driver);
  add("only qualified direct import",/^import P196\.OriginalMotifScalarRightStockPositive\n/.test(source));
  add("source inert proof vocabulary",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(source)));
  add("driver inert proof vocabulary",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(driver)));
  add("own source ends namespace",source.trimEnd().endsWith("end "+mod));
  const parsed=H.contractDeclarations(source),D=I.declarations;
  add("declaration cardinality",parsed.length===16&&D.declarations.length===16);
  add("public cardinality",parsed.filter(d=>!d.private).length===3);
  add("private cardinality",parsed.filter(d=>d.private).length===13);
  add("whole declaration source",D.full_source_utf8===source);
  for(let i=0;i<parsed.length;i++){
    const p=parsed[i],d=D.declarations[i],pre="declaration "+i+" "+p.name;
    add(pre+" name",d.name===p.name);
    add(pre+" private",d.private===p.private);
    add(pre+" full header",d.full_header===p.full_header);
    add(pre+" full body",d.full_declaration===p.full_declaration);
    add(pre+" span",d.source_start_utf16===p.source_start_utf16&&d.source_end_utf16===p.source_end_utf16);
    add(pre+" slice",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    add(pre+" UTF8 start",H.textPin(source.slice(0,d.source_start_utf16)).bytes===d.source_start_byte);
    add(pre+" UTF8 end",H.textPin(source.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);
    add(pre+" source identity",pin(d.source,I.subject.source));
    text(pre+" header identity",d.full_header,d.header_identity);
    text(pre+" body identity",d.full_declaration,d.declaration_identity);
  }
  const publicDecls=D.declarations.filter(d=>!d.private),T=I.types;
  const expectedAudits=publicDecls.map(d=>mod+"."+d.name);
  const sourceAudits=[...source.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  const driverAudits=[...driver.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  add("three source audits",same(sourceAudits,expectedAudits)&&sourceAudits.length===3);
  add("three ordered driver audits",same(driverAudits,expectedAudits));
  add("type audit order",same(T.ordered_axiom_audits,expectedAudits));
  add("source audit commands",same(T.source_axiom_commands,expectedAudits.map(n=>"#print axioms "+n)));
  add("full driver bytes",T.full_driver_utf8===driver);
  add("three types",T.types.length===3&&T.counts.public_types===3&&T.counts.ordered_audits===3);
  add("three full examples",([...driver.matchAll(/^example :/gm)]).length===3);
  for(let i=0;i<publicDecls.length;i++){
    const d=publicDecls[i],t=T.types[i],typ=H.typeFromHeader(d.full_header),ex="example : "+typ+" :=\n  @"+mod+"."+d.name,pre="public type "+i;
    add(pre+" name",t.qualified_name===mod+"."+d.name);
    add(pre+" source header",t.complete_source_type===d.full_header);
    add(pre+" full imported type",t.complete_imported_type===typ);
    add(pre+" exact full example",t.complete_imported_example===ex);
    add(pre+" driver extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===ex);
    add(pre+" source header extent",source.slice(t.source_start_utf16,t.source_end_utf16)===d.full_header);
    add(pre+" source identity",pin(t.source,I.subject.source));
    add(pre+" own audit",t.axiom_audit===mod+"."+d.name);
    text(pre+" type hash",typ,t.type_identity);
    text(pre+" example hash",ex,t.example_identity);
  }
  const providers=I.providers.providers;
  text("whole actual192 table",I.authority_raw.providers,I.authority.providers);
  text("whole current1125",I.authority_raw.current,I.authority.current);
  text("whole adoption32",I.authority_raw.adoption,I.authority.adoption);
  text("whole ratification32",I.authority_raw.ratification,I.authority.ratification);
  add("192 provider cardinality",providers.length===192);
  const checkQual=(name,q,m,s,o)=>{
    const i=providers.findIndex(p=>p.module===m),p=providers[i];
    add(name+" module exists",i>=0);
    if(!p)return;
    add(name+" correct array index",q.provider_index===i&&q.path==="providers["+i+"]");
    add(name+" module binding",q.module===m);
    add(name+" actual192 authority",pin(q.authority,I.authority.providers));
    add(name+" qualified status",q.status==="QUALIFIED_ACTUAL192");
    add(name+" exact source",pin(p.source,s)&&pin(q.source,s));
    add(name+" exact object",pin(p.object,o)&&pin(q.object,o));
    add(name+" preserved API",same(q.source_API,p.source_API||null));
    add(name+" preserved peer",same(q.source_peer,p.source_peer||null));
  };
  const CL=I.closure;
  add("40 module closure",CL.nodes.length===40&&CL.counts.modules===40);
  add("39 qualified imports",CL.counts.qualified_providers===39&&CL.counts.pending_parents===0&&CL.counts.own_pending===1);
  add("whole topological order",same(CL.topological_order,CL.nodes.map(n=>n.module)));
  const actualEdges=[],standardEdges=[];
  for(let i=0;i<CL.nodes.length;i++){
    const n=CL.nodes[i],pre="closure "+i+" "+n.module;
    text(pre+" whole source",n.full_source_utf8,n.source);
    const imports=[...n.full_source_utf8.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
    add(pre+" literal imports",same(imports,n.imports));
    add(pre+" index",n.index===i);
    for(const m of imports){
      if(m.startsWith("P196.")){actualEdges.push({from:n.module,to:m});add(pre+" predecessor "+m,CL.nodes.slice(0,i).some(x=>x.module===m));}
      else standardEdges.push({from:n.module,to:m});
    }
    if(n.module===mod){
      add(pre+" own source",pin(n.source,I.subject.source)&&n.full_source_utf8===source);
      add(pre+" no object",n.object===null&&n.status==="SOURCE_ONLY_UNCOMPILED");
      add(pre+" own driver",pin(n.qualification.driver,I.subject.driver));
    }else checkQual(pre,n.qualification,n.module,n.source,n.object);
  }
  add("whole exact project edge set",same(CL.edges,actualEdges));
  add("whole exact standard edge set",same(CL.standard_edges.map(e=>({from:e.from,to:e.to})),standardEdges));
  for(const e of CL.standard_edges)add("standard boundary "+e.from+" -> "+e.to,pin(e.boundary,I.sdk.inherited_Omega_SDK.document));
  const Q=I.qualification;
  add("39 supplier rows",Q.suppliers.length===39);
  add("no out of cone donor",Q.out_of_cone_literal_donors.length===0);
  add("qualification current closure",pin(Q.closure,I.document_pins.CLOSURE));
  add("qualification own source only",Q.own_object===null&&Q.own_status==="SOURCE_ONLY_UNCOMPILED");
  for(const r of Q.suppliers)checkQual("supplier "+r.module,r.qualification,r.module,r.source,r.object);
  const C=I.contracts;
  add("19 complete project contracts",C.contracts.length===19);
  add("nine complete project owners",C.whole_sources.length===9);
  for(const w of C.whole_sources)text("whole project owner "+w.module,w.full_source_utf8,w.source);
  for(const c of C.contracts){
    const w=C.whole_sources.find(w=>w.module===c.module),pre="contract "+c.index+" "+c.qualified_name;
    add(pre+" public",c.private!==true&&!/\bprivate\b/.test(c.full_header));
    add(pre+" owner exists",!!w);
    if(!w)continue;
    add(pre+" source",pin(c.source,w.source));
    add(pre+" exact declaration extent",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    add(pre+" exact header prefix",c.full_declaration.startsWith(c.full_header));
    add(pre+" UTF8 start",H.textPin(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte);
    add(pre+" UTF8 end",H.textPin(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
    text(pre+" header hash",c.full_header,c.header_identity);
    text(pre+" body hash",c.full_declaration,c.declaration_identity);
    const n=CL.nodes.find(n=>n.module===c.module);add(pre+" in actual import cone",!!n);
    if(n)checkQual(pre,c.current_qualification,c.module,c.source,n.object);
  }
  const S=I.sdk;
  add("official SDK release",S.release==="v4.19.0");
  add("28 SDK contracts",S.contracts.length===28);
  add("ten whole SDK owners",S.whole_sources.length===10);
  for(const w of S.whole_sources)text("whole SDK owner "+w.module,w.full_source_utf8,w.source);
  for(const c of S.contracts){
    const w=S.whole_sources.find(w=>w.module===c.module),pre="SDK "+c.index+" "+c.qualified_name;
    add(pre+" public",c.private!==true&&!/\bprivate\b/.test(c.full_header));
    add(pre+" whole owner",!!w);if(!w)continue;
    add(pre+" source pin",pin(c.source,w.source));
    add(pre+" exact declaration extent",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    add(pre+" header prefix",c.full_declaration.startsWith(c.full_header));
    add(pre+" UTF8 start",H.textPin(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte);
    add(pre+" UTF8 end",H.textPin(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
    text(pre+" full header identity",c.full_header,c.header_identity);
    text(pre+" full declaration identity",c.full_declaration,c.declaration_identity);
    add(pre+" official locator",typeof c.official_url==="string"&&/^https:\/\/(?:github\.com|raw\.githubusercontent\.com)\/leanprover\/lean4\//.test(c.official_url)&&c.official_url.includes("/v4.19.0/src/"));
  }
  add("five generated SDK bindings",S.generated_declaration_bindings.length===5);
  for(const g of S.generated_declaration_bindings){const c=S.contracts[g.contract_index];add("generated "+g.name+" owner",c&&c.qualified_name===g.owner&&pin(c.source,g.source)&&c.full_header===g.owner_header);}
  text("official Omega boundary",I.official_SDK_boundary_raw,S.inherited_Omega_SDK.document);
  for(const w of S.default_import_route.whole_route_sources||[])text("default SDK route "+w.module,w.full_source_utf8,w.source);
  for(const w of S.default_import_route.additional_route_sources||[])text("additional SDK route "+w.module,w.full_source_utf8,w.source);
  add("seven literal adapters",I.reuse.rows.length===7&&I.reuse.whole_donors.length===2);
  for(const w of I.reuse.whole_donors)text("whole literal donor "+w.module,w.full_source_utf8,w.source);
  for(const r of I.reuse.rows){
    const w=I.reuse.whole_donors.find(w=>w.module===r.donor.module),pre="reuse "+r.name,d=D.declarations.find(x=>x.name===r.name);
    add(pre+" exact whole body",r.donor.full_declaration===r.consumer.full_declaration&&r.consumer.full_declaration===d.full_declaration);
    add(pre+" exact whole header",r.donor.full_header===r.consumer.full_header&&r.consumer.full_header===d.full_header);
    add(pre+" donor slice",w.full_source_utf8.slice(r.donor.source_start_utf16,r.donor.source_end_utf16)===r.donor.full_declaration);
    add(pre+" consumer slice",source.slice(r.consumer.source_start_utf16,r.consumer.source_end_utf16)===r.consumer.full_declaration);
    add(pre+" current consumer",pin(r.consumer.source,I.subject.source));
    text(pre+" body identity",r.donor.full_declaration,r.declaration_identity);
    text(pre+" header identity",r.donor.full_header,r.header_identity);
    const n=CL.nodes.find(n=>n.module===r.donor.module);add(pre+" qualified imported donor",!!n);
    if(n)checkQual(pre,r.donor.qualification,r.donor.module,r.donor.source,n.object);
  }
  const A=I.addition;
  add("whole source addition",A.before===null&&A.after.source.full_source_utf8===source);
  add("whole driver addition",A.after.driver.full_driver_utf8===driver);
  add("addition current types",pin(A.imported_types,I.document_pins.TYPES));
  add("addition current packet",pin(A.source_packet,I.document_pins.SOURCE_PACKET));
  add("addition current source inverse",pin(A.audit_only_inverse,I.document_pins.SOURCE_INVERSE));
  const inv=I.source_inverse;
  add("audit-only successor source",inv.after.source.full_text===source);
  add("audit-only successor driver",inv.after.driver.full_text===driver);
  add("all declarations unchanged by audit",same(H.contractDeclarations(inv.before.source.full_text),H.contractDeclarations(source)));
  for(const r of inv.regions){const b=inv.before[r.file].full_text,a=inv.after[r.file].full_text;add("audit "+r.file+" unique",b.split(r.old).length===2);add("audit "+r.file+" forward",b.replace(r.old,r.new)===a);add("audit "+r.file+" reverse",a.replace(r.new,r.old)===b);}
  text("complete metadata inverse identity",JSON.stringify(I.metadata_inverse,null,2)+"\n",I.document_pins.METADATA_INVERSE);
  add("nine complete metadata inverses",I.metadata_inverse.pairs.length===9);
  for(const p of I.metadata_inverse.pairs){text("metadata before "+p.key,p.before.full_utf8,p.before.pin);text("metadata after "+p.key,p.after.full_utf8,p.after.pin);add("metadata current "+p.key,pin(p.after.pin,I.document_pins[p.key]));}
  for(const d of I.documents){text("whole component "+d.key,d.full_utf8,d.pin);add("parsed component "+d.key,same(JSON.parse(d.full_utf8),I[d.input_key]));}
  add("ordinary source-only status",I.packet.status==="SOURCE_ONLY_UNCOMPILED"&&I.packet.native_invocations===0&&I.packet.source_compiler_invocations===0&&I.packet.grid_evaluations===0&&I.packet.original_endpoint_requests===0&&I.packet.ref_mutations===0);
  add("source packet current whole source",I.packet.source_utf8===source);
  add("source packet current whole driver",I.packet.driver_utf8===driver);
  add("source packet ordered three audits",same(I.packet.ordered_axiom_audits,expectedAudits));
  const local=publicDecls.find(d=>d.name==="scalar_two_prefix_step"),global=publicDecls.find(d=>d.name==="returned_scalar_no_two_prefix");
  for(const term of ["MotifEdge a b","hLayout","hPositive","e.overflow = 1","e.rightAdded = 0","ScalarTwoPrefix b"])add("local retained scope "+term,local.full_header.includes(term));
  for(const term of ["0 < p","MotifEdge (f j) (f (j+1))","f p = f 0","centralDefect (f 0) ≠ 0","j ≤ p","¬ ScalarTwoPrefix (f j)"])add("return retained scope "+term,global.full_header.includes(term));
  add("exact stock positivity supplier",global.full_declaration.includes("returned_scalar_right_stock_pos p hp f e hreturn hinitial hNonzero"));
  add("exact complete return budget supplier",global.full_declaration.includes("returned_right_resource_increases p hp f e hreturn hne"));
  add("zero test resource",global.full_declaration.includes("(fun _ => 0) rfl"));
  add("actual wrap endpoint",global.full_declaration.includes("hforward (p-r) r")&&global.full_declaration.includes("simpa only [hreturn] using hend"));
  return {schema:"pure-static-source-type-api-checks-v1",subject:I.subject,comparisons:checks.length,checks,findings,execution:{Lean_invocations:0,native_invocations:0,grid_evaluations:0,provider_invocations:0,original_endpoint_requests:0}};
}
