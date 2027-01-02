function checkInfiniteScalarLegalCalendarPacket(I,H) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const pin=(n,w)=>{ck(n+".raw",typeof w?.raw==="string");if(typeof w?.raw==="string")eq(n+".pin",H.textPin(w.raw),w.pin);};
 const doc=n=>JSON.parse(I.documents[n].raw);
 const imports=raw=>[...H.maskLean(raw).matchAll(/^\s*import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const audits=raw=>[...H.maskLean(raw).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$/gm)].map(m=>m[1]);
 const header=r=>{const i=r.full_declaration.indexOf(" := by");return i<0?null:r.full_declaration.slice(0,i).trimEnd();};
 pin("source",I.source);pin("driver",I.driver);eq("source.subject",I.source.pin,I.subject.source);eq("driver.subject",I.driver.pin,I.subject.driver);
 eq("source.imports",imports(I.source.raw),["P196.OriginalMotifInfiniteScalarCoreReturn","P196.OriginalMotifReturnedScalarGrowthCalendar"]);
 eq("driver.imports",imports(I.driver.raw),[I.subject.module]);
 for(const[n,w]of Object.entries(I.documents)){pin("document."+n,w);eq("document.selected."+n,w.pin,I.document_pins[n]);}
 const D=doc("DECLARATIONS"),T=doc("TYPES"),C=doc("CLOSURE"),P=doc("CONTRACTS"),S=doc("SDK"),Q=doc("QUALIFICATION"),A=doc("ADDITION"),R=doc("REUSE"),W=doc("WORK");
 for(const[n,d]of Object.entries({D,T,C,P,S,Q,A,R}))eq(n+".subject",d.subject,I.subject);
 eq("source.complete_declarations_text",D.full_source_utf8,I.source.raw);
 const parsed=H.contractDeclarations(I.source.raw);
 eq("own.names",parsed.map(x=>x.name),["scalarCore_idempotent","infinite_scalar_legal_calendar"]);
 eq("own.visibility",parsed.map(x=>x.private),[true,false]);
 eq("own.counts",D.counts,{declarations:2,public:1,private:1});
 for(let i=0;i<D.declarations.length;i++){
  const r=D.declarations[i],p=parsed[i],n="own."+i;
  eq(n+".source",r.source,I.source.pin);eq(n+".name",r.name,p.name);eq(n+".extent",[r.source_start_utf16,r.source_end_utf16],[p.source_start_utf16,p.source_end_utf16]);
  eq(n+".slice",I.source.raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq(n+".whole",r.full_declaration,p.full_declaration);eq(n+".header",r.full_header,header(p));
  eq(n+".bytes",[r.source_start_byte,r.source_end_byte],[H.utf8(I.source.raw.slice(0,r.source_start_utf16)).length,H.utf8(I.source.raw.slice(0,r.source_end_utf16)).length]);
  eq(n+".header_hash",r.header_identity,H.textPin(r.full_header));eq(n+".body_hash",r.declaration_identity,H.textPin(r.full_declaration));
 }
 ck("type.count",T.types.length===1);const t=T.types[0],pub=D.declarations[1],type=H.typeFromHeader(pub.full_header);
 eq("type.source",t.source,I.source.pin);eq("type.header",t.complete_source_header,pub.full_header);eq("type.source_type",t.complete_source_type,type);eq("type.driver_type",t.complete_imported_type,type);
 eq("type.driver_projection",H.typeFromHeader(t.complete_imported_header.replace(/^example\b/,"theorem infinite_scalar_legal_calendar")),type);
 eq("type.example",t.complete_imported_example,I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16));
 eq("type.driver_header",t.complete_imported_header,I.driver.raw.slice(t.driver_start_utf16,I.driver.raw.indexOf(" :=\n  infinite_scalar_legal_calendar",t.driver_start_utf16)));
 eq("type.header_extent",I.source.raw.slice(t.source_start_utf16,t.source_end_utf16),pub.full_header);
 eq("type.declaration_extent",I.source.raw.slice(t.source_start_utf16,t.source_declaration_end_utf16),pub.full_declaration);
 eq("type.header_bytes",[t.source_start_byte,t.source_end_byte],[H.utf8(I.source.raw.slice(0,t.source_start_utf16)).length,H.utf8(I.source.raw.slice(0,t.source_end_utf16)).length]);
 eq("type.declaration_end_byte",t.source_declaration_end_byte,H.utf8(I.source.raw.slice(0,t.source_declaration_end_utf16)).length);
 eq("type.driver_bytes",[t.driver_start_byte,t.driver_end_byte],[H.utf8(I.driver.raw.slice(0,t.driver_start_utf16)).length,H.utf8(I.driver.raw.slice(0,t.driver_end_utf16)).length]);
 eq("type.hash",t.type_identity,H.textPin(type));eq("type.example_hash",t.example_identity,H.textPin(t.complete_imported_example));eq("type.header_hash",t.header_identity,H.textPin(pub.full_header));
 eq("type.WORK_header",W.complete_public_header,pub.full_header);
 ck("type.six_lets",(pub.full_header.match(/\blet\b/g)||[]).length===6);
 ck("type.final_budget",pub.full_header.endsWith("budgetSum grow p = 2 * budgetSum terminalGain p"));
 ck("type.offset_outside_modulo",pub.full_header.includes("(e (a+((j+1) % p))).overflow"));
 ck("type.synthetic_gain",pub.full_header.includes("if (e (a+j)).overflow = 0 then 0")&&pub.full_header.includes("(f (a+j)).center.toList.length"));
 eq("audits.source",audits(I.source.raw),T.ordered_axiom_audits);eq("audits.driver",audits(I.driver.raw),T.ordered_axiom_audits);
 eq("audits.names",T.ordered_axiom_audits,[I.subject.module+".infinite_scalar_legal_calendar"]);
 eq("audits.source_commands",T.source_axiom_commands,T.ordered_axiom_audits.map(x=>"#print axioms "+x));eq("audits.driver_commands",T.driver_axiom_commands,T.source_axiom_commands);
 eq("types.driver",T.driver,I.driver.pin);eq("types.driver_raw",T.full_driver_utf8,I.driver.raw);
 ck("driver.budget_namespace",I.driver.raw.includes("open P196.OriginalMotifCycleBudget\n"));
 for(const k of ["source","driver"]){const m=H.maskLean(I[k].raw);ck(k+".autoImplicit",m.includes("set_option autoImplicit false"));ck(k+".async",m.includes("set_option Elab.async false"));ck(k+".proof_integrity",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(m));ck(k+".no_execution",!/#(?:eval|reduce|synth)\b/.test(m));}
 for(const[n,w]of Object.entries(I.authority))pin("authority."+n,w);
 const authority={providers:I.authority.providers.pin,current:I.authority.current.pin,adoption:I.authority.adoption.pin,ratification:I.authority.ratification.pin};
 for(const[n,d]of Object.entries({closure:C,contracts:P,qualification:Q}))eq(n+".authority",d.current_authority,authority);
 const providers=JSON.parse(I.authority.providers.raw).providers;ck("authority221",providers.length===221);
 const nodes=new Map(C.nodes.map(x=>[x.module,x]));ck("closure.unique",nodes.size===C.nodes.length);eq("closure.root",C.root,I.subject.module);eq("closure.order",C.topological_order,C.nodes.map(x=>x.module));
 const es=[],ss=[];
 for(const n of C.nodes){
  const k="closure."+n.index;eq(k+".index",n.index,C.nodes.indexOf(n));eq(k+".hash",H.textPin(n.full_source_utf8),n.source);eq(k+".imports",imports(n.full_source_utf8),n.imports);
  for(const dep of n.imports){if(dep.startsWith("P196.")){es.push({from:n.module,to:dep});ck(k+".parent."+dep,nodes.has(dep));ck(k+".order."+dep,(nodes.get(dep)?.index??Infinity)<n.index);}else ss.push({from:n.module,to:dep});}
  if(n.module===I.subject.module){eq(k+".own_source",n.source,I.source.pin);eq(k+".own_text",n.full_source_utf8,I.source.raw);eq(k+".own_status",n.status,"OWN_SOURCE_ONLY_UNCOMPILED");ck(k+".own_no_object",n.object===null&&n.qualification===null);continue;}
  if(n.status==="QUALIFIED_ACTUAL221"){
   const i=providers.findIndex(x=>x.module===n.module),q=n.qualification,row=providers[i];ck(k+".provider_found",i>=0);eq(k+".provider_index",q.provider_index,i);eq(k+".path",q.path,["providers",i]);eq(k+".authority",q.authority,authority.providers);
   eq(k+".source",n.source,row?.source);eq(k+".object",n.object,row?.object);eq(k+".whole_provider",q.full_provider_row,row);eq(k+".qualification_source",q.source,n.source);eq(k+".qualification_object",q.object,n.object);eq(k+".qualification_status",q.status,n.status);
  }else{
   eq(k+".pending_status",n.status,"PENDING_SOURCE_NOT_QUALIFIED");ck(k+".pending_no_object",n.object===null);const p=I.pending.find(x=>x.tuple.module===n.module);ck(k+".pending_tuple",!!p);
   if(p){eq(k+".pending_source",p.tuple.source,n.source);eq(k+".pending_API",p.tuple.API,n.source_API);eq(k+".pending_peer",p.tuple.peer,n.source_peer);eq(k+".pending_qualification",p.tuple,n.qualification);}
  }
 }
 const sort=a=>a.map(x=>JSON.stringify(x)).sort();eq("closure.edges",sort(C.edges),sort(es));eq("closure.standard_edges",sort(C.standard_edges),sort(ss));
 eq("closure.counts",C.counts,{qualified:45,pending:10,own:1,total:56});ck("closure.actual_qualified_count",C.nodes.filter(x=>x.status==="QUALIFIED_ACTUAL221").length===45);
 eq("closure.direct_imports",C.direct_parents.map(x=>x.module),imports(I.source.raw));eq("closure.pending_list",C.reviewed_pending_parents,C.nodes.filter(x=>x.status==="PENDING_SOURCE_NOT_QUALIFIED").map(x=>x.qualification));
 for(const p of I.pending){
  const k="pending."+p.tuple.module;for(const q of ["source","driver","API"]){pin(k+"."+q,p[q]);eq(k+"."+q+"_pin",p[q].pin,p.tuple[q]);}
  const a=JSON.parse(p.API.raw),s=a.subject||a;eq(k+".API_source",s.source||a.source,p.tuple.source);eq(k+".API_driver",s.driver||a.driver,p.tuple.driver);
  const raw=a.full_source_utf8||s.full_source_utf8;if(raw!==undefined)eq(k+".API_full_source",raw,p.source.raw);
  if(p.peer){pin(k+".peer",p.peer);eq(k+".peer_pin",p.peer.pin,p.tuple.peer);const r=JSON.parse(p.peer.raw),s=r.subject||r;eq(k+".peer_status",r.status,p.tuple.peer_status);eq(k+".peer_source",s.source,p.tuple.source);eq(k+".peer_driver",s.driver,p.tuple.driver);eq(k+".peer_API",s.API||s.api,p.tuple.API);}
  else{eq(k+".explicit_pending",p.tuple.peer_status,"FINAL_CURRENT_API_PEER_PENDING");ck(k+".no_peer_inference",p.tuple.peer===null);}
  ck(k+".not_admitted",!providers.some(r=>r.module===p.tuple.module));
 }
 const rowCheck=(r,o,k)=>{ck(k+".owner",!!o);if(!o)return;eq(k+".source",r.source,o.source);eq(k+".slice",o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(k+".bytes",[r.source_start_byte,r.source_end_byte],[H.utf8(o.full_source_utf8.slice(0,r.source_start_utf16)).length,H.utf8(o.full_source_utf8.slice(0,r.source_end_utf16)).length]);eq(k+".header_hash",r.header_identity,H.textPin(r.full_header));eq(k+".body_hash",r.declaration_identity,H.textPin(r.full_declaration));ck(k+".header_prefix",r.full_declaration.startsWith(r.full_header));};
 const po=new Map(P.whole_sources.map(x=>[x.module,x]));ck("project.unique_owners",po.size===P.whole_sources.length);
 for(const o of P.whole_sources){const n=nodes.get(o.module);eq("project_owner."+o.module+".hash",H.textPin(o.full_source_utf8),o.source);eq("project_owner."+o.module+".source",o.source,n?.source);eq("project_owner."+o.module+".text",o.full_source_utf8,n?.full_source_utf8);eq("project_owner."+o.module+".qualification",o.qualification,n?.qualification);}
 for(const r of P.contracts){const k="project."+r.index;eq(k+".index",r.index,P.contracts.indexOf(r));rowCheck(r,po.get(r.module),k);eq(k+".qualification",r.current_qualification,nodes.get(r.module)?.qualification);}
 eq("project.names",P.contracts.map(x=>x.name),["Frame","MotifEdge","motifPower","Frame.word","Word","V","decimalLength","coreCenter","scalarCore","budgetSum","LegalScalarBoundary","infinite_scalar_core_return","returned_scalar_core_legal_calendar_budget"]);
 eq("project.counts",P.counts,{contracts:13,whole_sources:9,public:12,private_defining_dependencies:1,qualified_owners:6,pending_owners:3});
 for(const i of[11,12])eq("project.supplier_header."+i,P.contracts[i].full_header,header(P.contracts[i]));
 for(const b of P.generated_field_bindings){const r=P.contracts[b.contract_index];eq("project_field."+b.name+".owner",r?.qualified_name,b.owner);if(b.field)ck("project_field."+b.name+".field",r.full_declaration.includes(b.field));}
 const so=new Map(S.whole_sources.map(x=>[x.module,x]));ck("SDK.unique_owners",so.size===S.whole_sources.length);eq("SDK.release",S.release,"Lean v4.19.0");
 for(const o of S.whole_sources){eq("SDK_owner."+o.module+".hash",H.textPin(o.full_source_utf8),o.source);ck("SDK_owner."+o.module+".official_version",o.official_url.includes("/v4.19.0/"));}
 for(const r of S.contracts){eq("SDK."+r.index+".index",r.index,S.contracts.indexOf(r));rowCheck(r,so.get(r.module),"SDK."+r.index);eq("SDK."+r.index+".URL",r.official_url.replace("https://github.com/leanprover/lean4/blob/v4.19.0/","https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/"),so.get(r.module)?.official_url.replace("https://github.com/leanprover/lean4/blob/v4.19.0/","https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/"));}
 eq("SDK.names",S.contracts.map(x=>x.qualified_name),["Nat","List","Option","Eq","Or","And","Exists","Decidable","dite","ite","dif_pos","dif_neg","if_pos","if_neg","funext","Eq.trans","Eq.symm","Nat.add_zero","Nat.mod_lt","List.length","List.getD","Option.toList","Option.map"]);
 eq("SDK.counts",S.counts,{contracts:23,whole_sources:5,generated_bindings:15});
 for(const b of S.generated_declaration_bindings){const r=S.contracts[b.contract_index];eq("SDK_generated."+b.name+".owner",r?.qualified_name,b.owner);eq("SDK_generated."+b.name+".header",r?.full_header,b.owner_header);eq("SDK_generated."+b.name+".source",r?.source,b.source);}
 for(const o of S.default_import_route.whole_route_sources)eq("SDK_route."+o.module+".hash",H.textPin(o.full_source_utf8),o.source);
 eq("qualification.qualified",Q.qualified_suppliers,C.nodes.filter(x=>x.status==="QUALIFIED_ACTUAL221").map(x=>x.qualification));eq("qualification.pending",Q.pending_suppliers,C.reviewed_pending_parents);eq("qualification.counts",Q.counts,C.counts);eq("qualification.subject_status",Q.subject_status,"SOURCE_ONLY_UNCOMPILED");
 for(const[n,w]of Object.entries(I.history))pin("history."+n,w);
 const si=JSON.parse(I.history.source_inverse.raw),di=JSON.parse(I.history.driver_inverse.raw);
 for(const[n,w]of Object.entries({source_before:si.before,source_after:si.after,driver_before:di.before,driver_after:di.after}))pin("history."+n,w);
 eq("history.source_current",si.after.raw,I.source.raw);eq("history.driver_current",di.after.raw,I.driver.raw);
 let f=si.before.raw;for(let i=0;i<si.edits.length;i++){const e=si.edits[i];eq("inverse."+i+".before",f.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);f=f.slice(0,e.start_utf16)+e.after+f.slice(e.start_utf16+e.before.length);}eq("inverse.source_forward",f,si.after.raw);
 let b=si.after.raw;for(let i=si.edits.length-1;i>=0;i--){const e=si.edits[i];eq("inverse."+i+".after",b.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);b=b.slice(0,e.start_utf16)+e.before+b.slice(e.start_utf16+e.after.length);}eq("inverse.source_backward",b,si.before.raw);
 eq("history.headers_literal",H.contractDeclarations(si.before.raw).map(header),parsed.map(header));ck("history.two_sequencing_sites",si.edits.length===2&&si.edits.every(x=>x.after.includes("<;> rfl")));
 eq("inverse.driver_one_open",di.after.raw.replace(di.only_insertion,""),di.before.raw);eq("inverse.driver_exact_open",di.only_insertion,"open P196.OriginalMotifCycleBudget\n");
 eq("history.driver_type_application_audit_literal",di.before.raw.slice(di.before.raw.indexOf("example\n")),di.after.raw.slice(di.after.raw.indexOf("example\n")));
 eq("addition.before",A.before,{source:"",driver:""});eq("addition.after",A.after,{source:I.source.raw,driver:I.driver.raw});eq("addition.pins",A.after_pins,{source:I.source.pin,driver:I.driver.pin});
 eq("addition.headers",A.public_headers,[pub.full_header]);eq("addition.types",A.public_types,[type]);
 eq("reuse.private_copies",R.literal_private_adapters,[]);eq("reuse.new_helper",R.new_private_helpers.map(x=>x.full_declaration),[D.declarations[0].full_declaration]);
 eq("reuse.public_calls",R.public_supplier_reuse.map(x=>x.theorem),["infinite_scalar_core_return","returned_scalar_core_legal_calendar_budget"]);
 const body=doc("BODY_REVIEW"), bodyChecks=doc("BODY_CHECKS");
 eq("body_review.source",body.subject.source,I.source.pin);
 eq("body_review.driver",body.subject.driver,I.driver.pin);
 eq("body_review.full_source",body.complete_source_utf8,I.source.raw);
 eq("body_review.full_driver",body.complete_driver_utf8,I.driver.raw);
 eq("body_review.complete_header",body.complete_public_header,pub.full_header);
 eq("body_review.findings",body.findings,[]);
 eq("body_review.comparisons",body.comparison_count,71);
 eq("body_review.topics",body.mathematical_topic_count,8);
 eq("body_review.checks_count",bodyChecks.comparison_count,71);
 eq("body_review.checks_findings",bodyChecks.findings,[]);
 const observed=doc("NATIVE45_STATUS");
 eq("native45.record",C.reported_native45_dependency_status,I.documents.NATIVE45_STATUS.pin);
 eq("native45.authority",observed.current_authority,authority);
 for(const p of I.pending){const o=observed.modules.find(x=>x.module===p.tuple.module);eq("native45."+p.tuple.module+".outcome",p.tuple.native_observation.outcome,o?o.outcome:"OUTSIDE_FIXED45_SOURCE_ONLY_UNCOMPILED");if(o){eq("native45."+p.tuple.module+".source",o.source,p.tuple.source);eq("native45."+p.tuple.module+".driver",o.driver,p.tuple.driver);}}
 ck("native45.exact_two_rejected_parents",I.pending.filter(x=>x.tuple.native_observation.outcome==="ROOT_REPORTED_REJECTED_REPAIR_PENDING").length===2);
 const findings=checks.filter(x=>!x.pass);
 return{schema:"P196_INFINITE_SCALAR_LEGAL_CALENDAR_STATIC_CHECKS_V1",subject:I.subject,status:findings.length?"STATIC_FINDINGS":"COMPLETE_STATIC_SOURCE_TYPE_API_CHECKS_PENDING_NATIVE",checks,comparisons:checks.length,findings,scope:"Pure complete-source, full-type, callable-contract, SDK, authority, dependency and whole-inverse checks. No Lean execution or mathematical proof certification is claimed.",execution:{source_compilers:0,imported_type_compilers:0,native_calls:0,original_endpoint_requests:0,ref_mutations:0}};
}
