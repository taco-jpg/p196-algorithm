function checkNative48MeasuredRepairAPIs(I,H) {
 const checks=[],findings=[];
 const eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({name,actual:a,expected:b});};
 const truth=(n,b)=>eq(n,b,true),pin=v=>v?.document||v?.pin||v,norm=s=>s.replace(/\s/g,"");
 const head=d=>/\btheorem\b/.test(d.full_header)&&d.full_declaration.includes(" := by")?d.full_declaration.slice(0,d.full_declaration.indexOf(" := by")):d.full_header;
 for(const [k,w]of Object.entries(I))if(w?.pin&&typeof w.raw==="string")eq("whole."+k,H.textPin(w.raw),w.pin);
 const A=JSON.parse(I.API.raw),O=JSON.parse(I.old_API.raw),D=JSON.parse(I.declarations.raw),T=JSON.parse(I.types.raw),C=JSON.parse(I.contracts.raw),K=JSON.parse(I.SDK.raw),L=JSON.parse(I.closure.raw),Q=JSON.parse(I.qualification.raw);
 const V=JSON.parse(I.inverse.raw),P=JSON.parse(I.core_peer.raw),B=JSON.parse(I.providers.raw),U=JSON.parse(I.current.raw),OBS=JSON.parse(I.observation.raw);
 const mod=A.subject.module,G=mod==="P196.OriginalMotifReturnedScalarGrowthCalendar",R=V.repairs.find(r=>r.module===mod),subject={module:mod,source:I.source.pin,driver:I.driver.pin};
 eq("subject.API",A.subject,subject);
 for(const [k,d]of Object.entries({declarations:D,types:T,contracts:C,qualification:Q,closure:L}))eq("subject."+k,d.subject,subject);
 eq("API.full_source",A.full_source_utf8,I.source.raw);eq("API.source",A.source,I.source.pin);eq("API.driver",A.driver,I.driver.pin);
 eq("API.driver_full_text",A.complete_public_type_driver.full_utf8||A.complete_public_type_driver.full_driver_utf8,I.driver.raw);eq("API.driver_pin",A.complete_public_type_driver.source,I.driver.pin);
 eq("source.no_admission",/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(H.maskLean(I.source.raw)),false);
 eq("source.no_eval",/^#eval\b/m.test(H.maskLean(I.source.raw)),false);
 eq("driver.no_admission",/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(H.maskLean(I.driver.raw)),false);
 eq("repair.source_current",R.source.after,I.source.pin);eq("repair.source_text",R.source.after_utf8,I.source.raw);
 eq("repair.predecessor_source",O.source||O.subject.source,R.source.before);eq("repair.predecessor_text",O.full_source_utf8,R.source.before_utf8);
 for(const kind of ["source","driver"]){
  const z=R[kind];let f=z.before_utf8;
  eq("repair."+kind+".before",H.textPin(z.before_utf8),z.before);eq("repair."+kind+".after",H.textPin(z.after_utf8),z.after);
  for(let j=0;j<z.regions.length;j++){const r=z.regions[j];eq("repair."+kind+"."+j+".slice",f.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}
  eq("repair."+kind+".forward",f,z.after_utf8);
  for(let j=z.regions.length-1;j>=0;j--){const r=z.regions[j];eq("repair."+kind+"."+j+".after_slice",f.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);f=f.slice(0,r.offset_utf16)+r.before+f.slice(r.offset_utf16+r.after.length);}
  eq("repair."+kind+".reverse",f,z.before_utf8);eq("repair."+kind+".actual_current",z.after,I[kind].pin);
 }
 eq("repair.diagnostic",H.textPin(R.diagnostic_utf8),R.diagnostic);
 const pr=P.subject.repairs.find(p=>p.module===mod);
 eq("core.current_source",pr.source,I.source.pin);eq("core.current_driver",pr.driver,I.driver.pin);eq("core.prior_API",pr.prior_API,I.old_API.pin);eq("core.diagnostic",pr.original_diagnostic,R.diagnostic);
 eq("core.inverse",P.subject.whole_inverse,I.inverse.pin);eq("core.findings",P.findings,[]);
 const ds=H.contractDeclarations(I.source.raw),oldDs=H.contractDeclarations(R.source.before_utf8),publicDs=ds.filter(d=>!d.private),thms=publicDs.filter(d=>/^theorem\b/.test(d.full_header));
 eq("own.count",ds.length,G?1:16);eq("own.public_count",publicDs.length,G?1:3);eq("own.theorem_count",thms.length,1);eq("own.declaration_count",D.declarations.length,ds.length);
 for(let i=0;i<ds.length;i++){
  const d=ds[i],o=oldDs[i],m=D.declarations[i],p="own."+i;
  eq(p+".name",m.name,d.name);eq(p+".old_name",o.name,d.name);eq(p+".header",m.full_header,head(d));eq(p+".header_literal",head(d),head(o));
  eq(p+".declaration",m.full_declaration,d.full_declaration);eq(p+".source",m.source,I.source.pin);eq(p+".private",m.private,d.private);
  eq(p+".slice",I.source.raw.slice(m.source_start_utf16,m.source_end_utf16),m.full_declaration);
  eq(p+".byte_extent",[m.source_start_byte,m.source_end_byte],[H.utf8(I.source.raw.slice(0,m.source_start_utf16)).length,H.utf8(I.source.raw.slice(0,m.source_end_utf16)).length]);
  eq(p+".header_identity",m.header_identity,H.textPin(m.full_header));eq(p+".declaration_identity",m.declaration_identity,H.textPin(m.full_declaration));
  if(G||d.name!=="pack_bits")eq(p+".literal_complete",d.full_declaration,o.full_declaration);else truth(p+".private_measured",d.private);
 }
 const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),fullAudits=s=>audits(s).map(n=>n.includes(".")?n:mod+"."+n);
 eq("source.ordered_audits",fullAudits(I.source.raw),thms.map(d=>mod+"."+d.name));eq("driver.ordered_audits",audits(I.driver.raw),thms.map(d=>mod+"."+d.name));
 eq("type.count",T.types.length,publicDs.length);

 for(let i=0;i<T.types.length;i++){
  const t=T.types[i],d=publicDs[i],h=head(d),p="type."+i;
  eq(p+".name",t.name,d.name);eq(p+".source",t.source,I.source.pin);eq(p+".complete_header",t.complete_source_header||t.complete_source_type,h);
  const qt=G?H.typeFromHeader(h):i===0?"Type":i===1?"Nat → Nat → Nat → Nat → Cell":H.typeFromHeader(h);
  eq(p+".quantified",norm(G?t.complete_source_type:t.declaration_quantified_type),norm(qt));eq(p+".imported_type",norm(t.complete_imported_type),norm(qt));
  eq(p+".example_slice",I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq(p+".example_identity",H.textPin(t.complete_imported_example),t.example_identity);eq(p+".type_identity",H.textPin(t.complete_imported_type),t.type_identity);
  eq(p+".source_extent",I.source.raw.slice(t.source_start_utf16,t.source_end_utf16),G?d.full_declaration:h);
  eq(p+".source_bytes",[t.source_start_byte,t.source_end_byte],[H.utf8(I.source.raw.slice(0,t.source_start_utf16)).length,H.utf8(I.source.raw.slice(0,t.source_end_utf16)).length]);
  eq(p+".driver_bytes",[t.driver_start_byte,t.driver_end_byte],[H.utf8(I.driver.raw.slice(0,t.driver_start_utf16)).length,H.utf8(I.driver.raw.slice(0,t.driver_end_utf16)).length]);
  const ex=t.complete_imported_example,eh=ex.slice(0,ex.lastIndexOf(":=")).trim();
  if(G||i<2)eq(p+".actual_driver_type",norm(eh.replace(/^example\s*:\s*/,"")),norm(qt));
  else eq(p+".actual_driver_type",norm(H.typeFromHeader(eh.replace(/^example\b/,"theorem driver_example"))),norm(qt));
 }
 eq("API.public_types",A.public_types,T.types);eq("API.driver_types",A.complete_public_type_driver.types,T.types);
 eq("API.declarations",G?A.declarations.complete_declarations:A.own_declarations,D.declarations);eq("API.declarations_pin",G?A.declarations.document:A.complete_declarations,I.declarations.pin);
 eq("API.types_pin",G?A.full_public_types:A.full_type_packet,I.types.pin);eq("API.contracts_pin",pin(A.used_defining_contracts),I.contracts.pin);eq("API.SDK_pin",pin(A.standard_library_contracts),I.SDK.pin);
 eq("API.closure_pin",pin(A.dependency_closure),I.closure.pin);eq("API.qualification_pin",pin(A.current_qualification),I.qualification.pin);eq("API.source_inverse",A.source_repair_inverse,I.inverse.pin);
 for(const [kind,data]of [["project",C],["SDK",K]]){
  const owners=data.whole_sources||[];
  for(let i=0;i<owners.length;i++)eq(kind+".owner."+i,H.textPin(owners[i].full_source_utf8),owners[i].source);
  for(let i=0;i<data.contracts.length;i++){
   const c=data.contracts[i],w=owners.find(w=>w.source.git_blob===c.source.git_blob),p=kind+".contract."+i;
   truth(p+".whole_owner",!!w);if(!w)continue;
   eq(p+".slice",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
   eq(p+".bytes",[c.source_start_byte,c.source_end_byte],[H.utf8(w.full_source_utf8.slice(0,c.source_start_utf16)).length,H.utf8(w.full_source_utf8.slice(0,c.source_end_utf16)).length]);
   eq(p+".header_identity",H.textPin(c.full_header),c.header_identity);eq(p+".declaration_identity",H.textPin(c.full_declaration),c.declaration_identity);truth(p+".header_prefix",c.full_declaration.startsWith(c.full_header));
  }
 }
 eq("SDK.release",K.release,G?"Lean 4.19.0":"Lean v4.19.0");
 for(let i=0;i<(K.generated_declaration_bindings||[]).length;i++){
  const g=K.generated_declaration_bindings[i],ix=g.contract_index??g.owner_contract_index;
  if(ix!==undefined){truth("SDK.generated."+i+".index",!!K.contracts[ix]);eq("SDK.generated."+i+".source",g.source,K.contracts[ix].source);}
  else if(g.kind==="OWN_STRUCTURE_DERIVING_DECIDABLE_EQ"){
   const d=oldDs.find(d=>d.name===g.structure),n=ds.find(d=>d.name===g.structure);
   eq("SDK.generated."+i+".historical_source",g.source,R.source.before);eq("SDK.generated."+i+".literal_structure",g.complete_structure,n.full_declaration);
   eq("SDK.generated."+i+".unchanged_structure",d.full_declaration,n.full_declaration);eq("SDK.generated."+i+".handler",g.official_handler_source,K.contracts[g.official_handler_contract_index].source);
  }
 }
 for(const b of C.generated_field_bindings||[]){const c=C.contracts[b.contract_index];truth("project.generated."+b.name,!!c&&c.qualified_name===b.owner&&c.full_declaration.includes(b.field));}
 const authority=A.current_authority;
 eq("authority.providers",authority.providers,I.providers.pin);eq("authority.current",authority.current,I.current.pin);eq("authority.count",B.providers.length,233);
 eq("closure.authority",L.current_authority,authority);eq("qualification.authority",Q.current_authority,authority);
 eq("own.unconsumed",U.excluded_source_ids.includes(I.source.pin.git_blob),false);eq("own.unqualified",B.providers.some(r=>r.source.git_blob===I.source.pin.git_blob),false);
 const map=new Map(L.nodes.map(n=>[n.module,n])),edges=[],std=[];
 for(const n of L.nodes){
  eq("closure."+n.module+".whole",H.textPin(n.full_source_utf8),n.source);
  const imports=[...n.full_source_utf8.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);eq("closure."+n.module+".imports",n.imports,imports);
  for(const m of imports)(m.startsWith("P196.")?edges:std).push({from:n.module,to:m});
  if(n.module===mod){eq("closure.own.source",n.source,I.source.pin);eq("closure.own.full",n.full_source_utf8,I.source.raw);eq("closure.own.status",n.status,"OWN_FRESH_MEASURED_REPAIR_UNCOMPILED");eq("closure.own.object",n.object,null);}
  else if(n.status==="QUALIFIED_ACTUAL233"){
   const p=n.qualification,row=B.providers[p.provider_index];
   eq("qualified."+n.module+".module",row.module,n.module);eq("qualified."+n.module+".source",row.source,n.source);eq("qualified."+n.module+".object",row.object,n.object);
   eq("qualified."+n.module+".authority",p.authority,I.providers.pin);eq("qualified."+n.module+".qualification_source",p.source,n.source);eq("qualified."+n.module+".qualification_object",p.object,n.object);
  }else{
   eq("pending.only",n.module,"P196.OriginalMotifReturnedScalarBoundary");eq("pending.status",n.status,"REVIEWED_PARENT_NATIVE48_FULL_PASS_PENDING_ADOPTION");
   eq("pending.not_qualified",B.providers.some(r=>r.module===n.module&&H.equal(r.source,n.source)),false);
   const candidate=OBS.admitted_candidates.find(c=>c.module===n.module);eq("pending.actual_source",candidate.source,n.source);eq("pending.original_index",candidate.index,0);
  }
 }

 const sort=a=>a.slice().sort((x,y)=>JSON.stringify(x).localeCompare(JSON.stringify(y)));
 eq("closure.project_edges",sort(L.edges),sort(edges));eq("closure.standard_edges",sort(L.standard_edges.map(e=>({from:e.from,to:e.to}))),sort(std));for(const e of L.standard_edges)if(e.status!==undefined)eq("closure.standard_status."+e.from,e.status,"LEAN_4_19_STDLIB");eq("closure.topological",L.topological_order,L.nodes.map(n=>n.module));
 for(const e of edges){truth("closure.edge."+e.from+"."+e.to,map.has(e.to));truth("closure.order."+e.from+"."+e.to,L.topological_order.indexOf(e.to)<L.topological_order.indexOf(e.from));}
 eq("closure.qualified_count",L.nodes.filter(n=>n.status==="QUALIFIED_ACTUAL233").length,G?51:1);eq("closure.pending_count",L.nodes.filter(n=>n.module!==mod&&n.status!=="QUALIFIED_ACTUAL233").length,G?1:0);
 eq("qualification.closure",Q.closure,I.closure.pin);eq("qualification.observation",Q.actual_native48_observation,I.observation.pin);eq("qualification.failed_source",Q.failed_predecessor_source,R.source.before);
 const disp=OBS.source_dispositions.find(r=>r.index===Q.failed_predecessor_original_index);
 eq("failure.disposition_source",disp.source,R.source.before);truth("failure.rejected",/REJECT/.test(disp.status));
 eq("observation.findings",OBS.findings,[]);eq("observation.partition",OBS.status,"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES");
 for(const q of Q.qualified_imports){const row=B.providers[q.provider_index];eq("qualification.row."+q.module+".source",q.source,row.source);eq("qualification.row."+q.module+".object",q.object,row.object);}
 for(const w of C.whole_sources||[]){const n=map.get(w.module);truth("project.owner."+w.module+".closure",!!n);if(n)eq("project.owner."+w.module+".source",w.source,n.source);}
 if(G){
  eq("Growth.source_V_open",I.source.raw.split("open P196.OriginalArithmeticGuard (V)").length-1,1);eq("Growth.driver_V_open",I.driver.raw.split("open P196.OriginalArithmeticGuard (V)").length-1,1);
  eq("Growth.API.contracts",A.used_defining_contracts.contracts,C.contracts);eq("Growth.API.SDK",A.standard_library_contracts.contracts,K.contracts);
  eq("Growth.complete_six_lets",(T.types[0].complete_source_header.match(/\blet\s/g)||[]).length,6);
  for(const p of A.direct_parents){const n=map.get(p.module);eq("Growth.parent."+p.module+".source",p.source,n.source);eq("Growth.parent."+p.module+".qualification",p.qualification,n.qualification);}
 }else{
  const binding=JSON.parse(I.generated_binding.raw),di=JSON.parse(I.draft_inverse.raw);
  eq("Four.binding.subject",binding.subject,subject);eq("Four.binding.SDK",binding.retained_shared_SDK,I.SDK.pin);eq("Four.binding.draft",binding.retained_draft_API,I.draft_API.pin);
  const effective=K.generated_declaration_bindings.map(g=>g.kind==="OWN_STRUCTURE_DERIVING_DECIDABLE_EQ"?{...g,source:I.source.pin}:g);
  eq("Four.effective_generated",A.generated_SDK_bindings,effective);
  eq("Four.current_parent",A.direct_parents,[{module:Q.qualified_imports[0].module,source:Q.qualified_imports[0].source,status:Q.qualified_imports[0].status,qualification:Q.qualified_imports[0]}]);
  eq("Four.draft_inverse.before",di.before,I.draft_API.pin);eq("Four.draft_inverse.after",di.after,I.API.pin);eq("Four.draft_inverse.before_whole",H.textPin(di.full_before_utf8),di.before);eq("Four.draft_inverse.after_whole",H.textPin(di.full_after_utf8),di.after);
  for(const row of A.current_explicit_repair_SDK_contracts){const c=K.contracts[row.contract_index];eq("Four.repair_SDK."+row.name+".name",c.qualified_name,row.name);eq("Four.repair_SDK."+row.name+".owner",c.source,row.source);eq("Four.repair_SDK."+row.name+".header",c.header_identity,row.header_identity);eq("Four.repair_SDK."+row.name+".declaration",c.declaration_identity,row.declaration_identity);}
 }

 eq("counts.API.declarations",A.counts.declarations,ds.length);
 eq("counts.API.types",G?A.counts.public_types:A.counts.full_public_types,T.types.length);
 eq("counts.API.audits",G?A.counts.driver_axiom_audits:A.counts.axiom_audits,audits(I.driver.raw).length);
 eq("counts.API.project_contracts",A.counts.project_contracts,C.contracts.length);
 eq("counts.API.SDK_contracts",A.counts.SDK_contracts,K.contracts.length);
 eq("counts.API.source_bytes",A.counts.source_bytes,I.source.pin.bytes);
 eq("counts.API.driver_bytes",A.counts.driver_bytes,I.driver.pin.bytes);
 eq("counts.qualification.qualified",Q.counts.qualified,Q.qualified_imports.length);
 eq("counts.qualification.pending",Q.counts.pending,Q.pending_imports.length);
 eq("qualification.own.source",Q.own.source,I.source.pin);
 eq("qualification.own.driver",Q.own.driver,I.driver.pin);
 eq("qualification.own.object",Q.own.object,null);
 eq("failure.original_result",V.original_result,OBS.documents.result);
 eq("failure.original_inventory",V.original_inventory,OBS.documents.inventory);
 return {schema:"P196_NATIVE48_MEASURED_REPAIR_COMPLETE_STATIC_RESULT_V1",status:findings.length?"FINDINGS":"PASS_STATIC_SOURCE_TYPE_SDK_CLOSURE_AND_API_ONLY",subject:{...subject,API:I.API.pin},comparisons:checks.length,checks,findings,retained_core:I.core_peer.pin,current_authority:authority,counts:{declarations:ds.length,public_types:T.types.length,audits:audits(I.driver.raw).length,project_contracts:C.contracts.length,SDK_contracts:K.contracts.length,qualified_imports:G?51:1,pending_imports:G?1:0},execution:{Lean:0,compiler:0,native:0,observer:0,adopter:0,graph:0,original_endpoint:0,ref_mutations:0}};
}
