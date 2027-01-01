function check(I,H,P){
 const checks=[];const eq=(name,a,b)=>checks.push({name,ok:H.equal(a,b)}),yes=(name,a)=>checks.push({name,ok:!!a});
 const A=I.API,O=I.prior_API,D=I.documents;const ds=D.declarations.value,ts=D.types.value,C=D.closure.value,CT=D.contracts.value,SD=D.standard.value,R=D.reuse.value,AD=D.addition.value;
 for(const [k,v] of Object.entries(D))eq("document hash "+k,H.textPin(v.raw),v.pin);
 eq("current source",H.textPin(I.source),A.subject.source);eq("current source literal",I.source,A.subject.full_source_utf8);
 eq("current driver",H.textPin(I.driver),A.subject.driver);eq("current driver literal",I.driver,A.subject.full_driver_utf8);
 eq("driver unchanged",A.subject.driver,O.subject.driver);eq("ordered audits unchanged",A.ordered_axiom_audits,O.ordered_axiom_audits);
 eq("whole driver embedded",A.complete_public_type_driver,I.driver);eq("type packet driver",ts.whole_driver_utf8,I.driver);
 eq("declaration table embedded",A.own_declarations,ds.declarations);eq("type table embedded",A.public_types,ts.types);
 eq("project table embedded",A.direct_defining_contracts,CT.contracts);
 eq("declaration source",ds.source,A.subject.source);eq("types source",ts.source,A.subject.source);eq("types driver",ts.driver,A.subject.driver);
 eq("standard unchanged from prior peer",A.standard_library_contracts,O.standard_library_contracts);
 eq("authority providers",A.current_authority.providers,I.authority.providers);
 eq("authority context",A.current_authority.context,I.authority.context);
 eq("authority adoption",A.current_authority.adoption,I.authority.adoption);
 eq("authority ratification",A.current_authority.ratification,I.authority.ratification);
 eq("closure authority",C.current_authority,A.current_authority);eq("contract authority",CT.current_authority,A.current_authority);
 const parsed=P.contractDeclarations(I.source);
 eq("declaration names",ds.declarations.map(x=>x.name),parsed.map(x=>x.name));
 for(const d of ds.declarations){
  const p=parsed.find(x=>x.name===d.name);
  eq("own header "+d.name,d.full_header,p.full_header);eq("own full declaration "+d.name,d.full_declaration,p.full_declaration);
  eq("own extent "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq("own byte start "+d.name,H.textPin(I.source.slice(0,d.source_start_utf16)).bytes,d.source_start_byte);
  eq("own byte end "+d.name,H.textPin(I.source.slice(0,d.source_end_utf16)).bytes,d.source_end_byte);
  eq("own header digest "+d.name,H.textPin(d.full_header),d.header_identity);
  eq("own declaration digest "+d.name,H.textPin(d.full_declaration),d.declaration_identity);
  eq("own source binding "+d.name,d.source,A.subject.source);
 }
 for(const t of ts.types){
  const d=ds.declarations.find(x=>x.name===t.name),old=O.public_types.find(x=>x.name===t.name);
  eq("public source type "+t.name,t.complete_source_type,d.full_header);
  eq("public full imported type unchanged "+t.name,t.complete_imported_type,old.complete_imported_type);
  eq("public full example unchanged "+t.name,t.complete_imported_example,old.complete_imported_example);
  eq("public source binding "+t.name,t.source,A.subject.source);
  eq("public source start "+t.name,t.source_start_utf16,d.source_start_utf16);
  eq("public source end "+t.name,t.source_end_utf16,d.source_end_utf16);
  eq("public driver extent "+t.name,I.driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq("public type digest "+t.name,H.textPin(t.complete_imported_type),t.type_identity);
  eq("public example digest "+t.name,H.textPin(t.complete_imported_example),t.example_identity);
 }
 const get=(o,path)=>path.reduce((x,k)=>x?.[k],o);
 for(const n of C.nodes){
  eq("whole closure source "+n.module,H.textPin(n.full_source_utf8),n.source);
  eq("literal imports "+n.module,[...P.maskLean(n.full_source_utf8).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),n.imports);
  if(n.module===A.subject.module){
   eq("own node source",n.source,A.subject.source);eq("own node object",n.object,null);eq("own node qualification",n.qualification,null);
  }else{
   const row=get(I.providers,n.qualification.path);
   eq("provider module "+n.module,row?.module,n.module);eq("provider source "+n.module,row?.source,n.source);eq("provider object "+n.module,row?.object,n.object);
   eq("provider complete scope "+n.module,row,n.qualification.complete_original_scope);
   eq("provider authority "+n.module,n.qualification.authority,I.authority.providers);
  }
 }
 eq("closure counts",C.counts,{project_modules:15,qualified_imported:14,pending_imported:0,own_uncompiled:1});
 const contractShape=x=>{const y={...x};delete y.current_qualification;return y;};
 eq("all project contracts literal apart from qualification",CT.contracts.map(contractShape),O.direct_defining_contracts.map(contractShape));
 for(const w of CT.whole_sources){
  eq("project whole source "+w.module,H.textPin(w.full_source_utf8),w.source);
  const n=C.nodes.find(x=>x.module===w.module);eq("project source in closure "+w.module,w.source,n?.source);
 }
 for(const c of CT.contracts){
  const w=CT.whole_sources.find(x=>x.module===c.module);
  eq("project declaration extent "+c.name,w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq("project header digest "+c.name,H.textPin(c.full_header),c.header_identity);
  eq("project declaration digest "+c.name,H.textPin(c.full_declaration),c.declaration_identity);
  eq("project source pin "+c.name,c.source,w.source);
  const row=get(I.providers,c.current_qualification.path);
  eq("project owner source "+c.name,row?.source,c.source);
  eq("project owner module "+c.name,row?.module,c.module);
  eq("project owner authority "+c.name,c.current_qualification.authority,I.authority.providers);
 }
 for(const w of SD.whole_sources)eq("SDK whole source "+w.module,H.textPin(w.full_source_utf8),w.source);
 for(const c of SD.contracts){
  const w=SD.whole_sources.find(x=>x.module===c.module);
  eq("SDK declaration extent "+c.qualified_name,w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq("SDK source pin "+c.qualified_name,c.source,w.source);
  eq("SDK header digest "+c.qualified_name,H.textPin(c.full_header),c.header_identity);
  eq("SDK declaration digest "+c.qualified_name,H.textPin(c.full_declaration),c.declaration_identity);
 }
 for(const w of R.whole_donors)eq("reuse whole donor "+w.module,H.textPin(w.full_source_utf8),w.source);
 for(const cp of R.copies){
  const w=R.whole_donors.find(x=>x.module===cp.donor.module);
  eq("literal donor "+cp.index,cp.local.complete_declaration,cp.donor.complete_declaration);
  eq("donor extent "+cp.index,w.full_source_utf8.slice(cp.donor.source_start_utf16,cp.donor.source_end_utf16),cp.donor.complete_declaration);
  eq("local extent "+cp.index,I.source.slice(cp.local.source_start_utf16,cp.local.source_end_utf16),cp.local.complete_declaration);
  eq("local pin "+cp.index,cp.local.source,A.subject.source);
  eq("donor identity "+cp.index,H.textPin(cp.donor.complete_declaration),cp.donor.identity);
  eq("local identity "+cp.index,H.textPin(cp.local.complete_declaration),cp.local.identity);
 }
 eq("addition source",AD.full_source_after_utf8,I.source);eq("addition driver",AD.full_driver_after_utf8,I.driver);
 eq("empty original source",AD.full_source_before_utf8,"");eq("empty original driver",AD.full_driver_before_utf8,"");
 eq("addition inverse source",AD.inverse.source_after_to_before,"");eq("addition inverse driver",AD.inverse.driver_after_to_before,"");
 const M=I.measured;eq("original rejection",M.receipt.value.status,"REJECTED");eq("old rejected identity",M.receipt.value.source,O.subject.source);
 eq("qualified receipt original",M.qualified_receipt.value.original,M.receipt.value);
 eq("no rejected object",M.qualified_receipt.value.usable_fresh_object,false);
 eq("consumed source",M.consumed.value.target.source,O.subject.source);
 eq("old reentry false",M.consumed.value.reentry_allowed,false);
 eq("measured old API",M.consumed.value.target.api,A.measured_predecessor.API);
 eq("measured stdout SHA",M.receipt.value.stdout.sha256,A.measured_predecessor.stdout.sha256);
 eq("whole result inventory",M.result.value.inventory,M.inventory.pin);
 eq("retained core findings",I.core_checks.findings,[]);
 yes("fresh source differs",A.subject.source.git_blob!==O.subject.source.git_blob);
 yes("fresh source absent current context",!I.context.excluded_source_ids.includes(A.subject.source.git_blob));
 eq("no reviewer compiler action",A.source_compiler_invocations,0);
 eq("no reviewer imported driver action",A.imported_driver_invocations,0);
 return {schema:"P196_ESCAPE_TRACE_NATIVE21_REPAIR_PEER_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok)};
}