
function checkFrontierNative47RepairAPI(I,H){
 const checks=[],findings=[];
 function ck(name,pass){const r={name,pass:!!pass};checks.push(r);if(!pass)findings.push(r);}
 function eq(name,a,b){ck(name,H.equal(a,b));}
 const W=I.documents,N={};
 for(const[k,w]of Object.entries(W)){ck("wrapper."+k+".raw",!!w&&typeof w.raw==="string");if(w&&typeof w.raw==="string")eq("wrapper."+k+".pin",H.textPin(w.raw),w.pin);}
 for(const[k,w]of Object.entries(I.components)){eq("component."+k+".pin",H.textPin(w.raw),w.pin);N[k]=JSON.parse(w.raw);}
 const A=JSON.parse(W.API.raw),Old=JSON.parse(W.OLD_API.raw),D=N.DECLARATIONS,T=N.TYPES,P=N.CONTRACTS,S=N.SDK,C=N.CLOSURE,Q=N.QUALIFICATION;
 const source=W.SOURCE,driver=W.DRIVER,primary=JSON.parse(W.PRIMARY.raw).subjects.find(s=>s.module===A.module);
 ck("primary.subject.present",!!primary);
 eq("subject.source",A.subject.source,source.pin);eq("subject.driver",A.subject.driver,driver.pin);eq("subject.module",A.subject.module,A.module);
 eq("top.source",A.source,source.pin);eq("top.driver",A.driver,driver.pin);
 eq("source.full",A.full_source_utf8,source.raw);eq("declarations.source",D.full_source_utf8,source.raw);
 eq("declarations.reference",A.complete_declarations,I.components.DECLARATIONS.pin);eq("declarations.inline",A.own_declarations,D.declarations);
 eq("types.reference",A.full_type_packet,I.components.TYPES.pin);eq("types.inline",A.public_types,T.types);
 eq("driver.reference",A.complete_public_type_driver.source,driver.pin);eq("driver.full",A.complete_public_type_driver.full_driver_utf8,driver.raw);
 eq("driver.types",A.complete_public_type_driver.types,T.types);eq("driver.canonical",T.full_driver_utf8,driver.raw);
 const auditNames=xs=>(xs||[]).map(x=>{const n=x.replace(/^#print axioms\s+/,"");return n.includes(".")?n:A.namespace+"."+n;});
 const sourceAuditNames=[...source.raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
 const driverAuditNames=[...driver.raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
 eq("audits.names",auditNames(A.ordered_axiom_audits),auditNames(T.ordered_axiom_audits||T.driver_axiom_commands));
 eq("audits.source",auditNames(A.source_axiom_commands),auditNames(T.source_axiom_commands));eq("audits.driver",auditNames(A.driver_axiom_commands),auditNames(T.driver_axiom_commands));
 eq("audits.actual_source",auditNames(A.source_axiom_commands),auditNames(sourceAuditNames));eq("audits.actual_driver",auditNames(A.driver_axiom_commands),auditNames(driverAuditNames));
 eq("counts.types",A.counts.full_types,T.types.length);eq("counts.declarations",A.counts.declarations,D.declarations.length);
 const oldTypes=Old.public_types||[];
 eq("types.retained.count",T.types.length,oldTypes.length);
 for(const [i,t]of T.types.entries()){
  const n="type."+i;eq(n+".source",t.source,source.pin);
  eq(n+".source.extent",source.raw.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
  eq(n+".source.byte.start",H.utf8(source.raw.slice(0,t.source_start_utf16)).length,t.source_start_byte);
  eq(n+".source.byte.end",H.utf8(source.raw.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  eq(n+".driver.extent",driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq(n+".type.identity",H.textPin(t.complete_imported_type),t.type_identity);
  eq(n+".example.identity",H.textPin(t.complete_imported_example),t.example_identity);
  for(const f of ["complete_source_type","complete_imported_type","complete_driver_type","complete_imported_example","axiom_audit"])eq(n+".retained."+f,t[f],oldTypes[i][f]);
  const decl=D.declarations.find(d=>d.name===t.name);ck(n+".declaration",!!decl);
  if(decl){const end=decl.full_declaration.indexOf(" := by");ck(n+".complete.delimiter",end>=0);if(end>=0)eq(n+".complete.header",decl.full_declaration.slice(0,end),t.complete_source_type);}
 }
 eq("contracts.selector",A.used_defining_contracts,{document:I.components.CONTRACTS.pin,path:["contracts"]});
 eq("contracts.inline",A.direct_defining_contracts,P.contracts);eq("contracts.count",A.counts.project_contracts,P.contracts.length);
 eq("SDK.reference",A.standard_library_contracts.document,I.components.SDK.pin);eq("SDK.release",A.standard_library_contracts.release,S.release);
 eq("SDK.inline",A.standard_library_contracts.complete_contracts,S.contracts);eq("SDK.generated",A.standard_library_contracts.generated_declaration_bindings,S.generated_declaration_bindings);
 eq("SDK.count",A.counts.SDK_contracts,S.contracts.length);
 for(const [i,b]of S.generated_declaration_bindings.entries()){
  const r=S.contracts[b.contract_index],n="SDK.generated."+i;ck(n+".locator",!!r&&Number.isInteger(b.contract_index));
  if(r){eq(n+".owner",r.qualified_name,b.parent||b.owner);eq(n+".source",r.source,b.source);
   if(b.owner_header!==undefined)eq(n+".header",r.full_header,b.owner_header);
   if(b.module!==undefined)eq(n+".module",r.module,b.module);
   ck(n+".name_scope",b.name.startsWith((b.parent||b.owner)+"."));
  }
 }
 for(const [i,r]of S.contracts.entries()){
  const o=S.whole_sources.find(x=>x.source.git_blob===r.source.git_blob);ck("SDK.owner."+i,!!o);
  if(o){eq("SDK.extent."+i,o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq("SDK.official."+i,r.official_url.replace("https://github.com/leanprover/lean4/blob/","https://raw.githubusercontent.com/leanprover/lean4/"),o.official_url.replace("https://github.com/leanprover/lean4/blob/","https://raw.githubusercontent.com/leanprover/lean4/"));}
 }
 eq("closure.reference",A.dependency_closure,I.components.CLOSURE.pin);
 eq("qualification.reference",A.current_qualification,I.components.QUALIFICATION.pin);
 eq("authority.closure",A.current_authority,C.current_authority);eq("authority.qualification",A.current_authority,Q.current_authority);
 eq("authority.contracts",A.current_authority,P.current_authority);eq("authority.primary",A.current_authority,JSON.parse(W.PRIMARY.raw).authority);
 eq("counts.qualified",A.counts.qualified_suppliers,Q.qualified_suppliers.length);
 eq("counts.pending",A.counts.pending_suppliers,Q.pending_suppliers.length);
 eq("closure.root",C.root,A.module);eq("closure.node_count",C.counts.nodes,C.nodes.length);
 const own=C.nodes.find(n=>n.module===A.module);ck("closure.own",!!own);
 if(own){eq("closure.own.source",own.source,source.pin);eq("closure.own.full",own.full_source_utf8,source.raw);eq("closure.own.uncompiled",own.status,"SOURCE_ONLY_UNCOMPILED_MEASURED_REPAIR");ck("closure.own.no_object",own.object===undefined||own.object===null);}
 for(const[qidx,q]of Q.qualified_suppliers.entries()){
  const n=C.nodes.find(n=>n.module===q.module);ck("qualified."+qidx+".node",!!n);
  if(n){eq("qualified."+qidx+".source",n.source,q.source);eq("qualified."+qidx+".object",n.object,q.object);eq("qualified."+qidx+".provider_row",n.provider_row,q.provider_row);eq("qualified."+qidx+".status",n.status,"QUALIFIED_ACTUAL229");}
 }
 for(const[pidx,p]of Q.pending_suppliers.entries()){
  const n=C.nodes.find(n=>n.module===p.module),a=A.parents.find(n=>n.module===p.module);
  ck("pending."+pidx+".node",!!n);ck("pending."+pidx+".API_parent",!!a);
  if(n){eq("pending."+pidx+".source",n.source,p.source);ck("pending."+pidx+".no_object",n.object===undefined||n.object===null);}
  if(a){eq("pending."+pidx+".API",a.API,p.API);eq("pending."+pidx+".peer",a.peer,p.peer);eq("pending."+pidx+".source",a.source,p.source);}
 }
 for(const[i,r]of P.contracts.entries()){
  const n=C.nodes.find(n=>n.module===r.module);ck("project_contract."+i+".node",!!n);if(n){eq("project_contract."+i+".current_source",r.source,n.source);eq("project_contract."+i+".literal_extent",n.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);}
 }
 for(const[i,p]of (A.direct_parents||[]).entries()){const n=C.nodes.find(n=>n.module===p.module);ck("direct_parent."+i+".node",!!n);if(n)eq("direct_parent."+i+".source",p.source,n.source);}
 eq("addition.reference",A.whole_addition,I.components.ADDITION.pin);eq("addition.packet",A.source_packet,I.components.ADDITION.pin);
 eq("work.reference",A.WORK,I.components.WORK.pin);eq("reuse.reference",A.literal_reuse.document,I.components.REUSE.pin);eq("reuse.literal_donors",A.literal_reuse.donors,N.REUSE.donors);
 eq("history.API",A.history.retained_API,W.OLD_API.pin);eq("history.driver",A.history.unchanged_driver,driver.pin);
 eq("history.source",A.history.actual_rejected_source,W.OLD_SOURCE.pin);
 eq("history.inverse",A.history.source_inverse,W.SOURCE_INVERSE.pin);eq("history.diagnostic",A.history.measured_diagnostic,W.DIAGNOSTIC.pin);
 eq("history.components",A.history.complete_component_history,I.components.HISTORY.pin);
 eq("peer.retained",A.distinct_peer.retained_whole_review,W.OLD_PEER.pin);
 eq("peer.current.pending",A.distinct_peer.status,"CURRENT_REPAIR_FULL_PEER_PENDING");
 if(W.BODY_PEER){eq("peer.body.reference",A.distinct_peer.current_body_peer,W.BODY_PEER.pin);const b=JSON.parse(W.BODY_PEER.raw);eq("peer.body.findings",b.findings,[]);eq("peer.body.source",b.subject.source,source.pin);eq("peer.body.driver",b.subject.driver,driver.pin);}
 else eq("peer.body.not_invented",A.distinct_peer.current_body_peer,null);
 eq("static.primary",A.static_checks.checks,I.author_checks);eq("static.comparisons",A.static_checks.comparisons,I.author_replay.comparisons);eq("static.findings",I.author_replay.findings,[]);
 eq("static.exact_reproduction",H.textPin(JSON.stringify(I.author_replay,null,2)+"\n"),I.author_checks);
 eq("primary.API",primary.API,W.API.pin);eq("primary.closure",primary.closure,I.components.CLOSURE.pin);eq("primary.source",primary.source,source.pin);eq("primary.driver",primary.driver,driver.pin);
 const inv=JSON.parse(W.API_INVERSE.raw);eq("API_inverse.before.pin",inv.before,W.OLD_API.pin);eq("API_inverse.after.pin",inv.after,W.API.pin);
 eq("API_inverse.before.bytes",inv.before_utf8,W.OLD_API.raw);eq("API_inverse.after.bytes",inv.after_utf8,W.API.raw);
 eq("API_inverse.before.hash",H.textPin(inv.before_utf8),inv.before);eq("API_inverse.after.hash",H.textPin(inv.after_utf8),inv.after);
 eq("API_inverse.source",inv.source_inverse,W.SOURCE_INVERSE.pin);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("execution."+k,A[k],0);
 eq("API.findings",A.findings,[]);
 return {schema:"P196_FRONTIER_NATIVE47_REPAIR_FINAL_API_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",subject:{module:A.module,source:source.pin,driver:driver.pin,API:W.API.pin},comparisons:checks.length,findings,checks,scope:"Independent exact API/type provenance, SDK generated-owner, current historical229 closure, retained-peer and complete API inverse joins. Mathematical body reviews are retained separately.",execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,observer_invocations:0,adopter_invocations:0,original_endpoint_requests:0,ref_mutations:0}};
}
function checkFrontierNative47MetadataInverse(I,H){
 const checks=[],findings=[];function eq(name,a,b){const r={name,pass:H.equal(a,b)};checks.push(r);if(!r.pass)findings.push(r);}
 const w=I.inverse,row=I.row,d=JSON.parse(w.raw);
 eq("inverse.wrapper",H.textPin(w.raw),w.pin);eq("index.inverse",row.inverse,w.pin);
 eq("before.pin",d.before,row.before);eq("after.pin",d.after,row.after);
 eq("before.full.identity",d.before_utf8===null?null:H.textPin(d.before_utf8),row.before);
 eq("after.full.identity",H.textPin(d.after_utf8),row.after);
 eq("current.component.identity",I.current.pin,row.after);eq("current.component.full",I.current.raw,d.after_utf8);
 return{schema:"P196_FRONTIER_NATIVE47_COMPLETE_METADATA_INVERSE_CHECKS_V1",component:row.component,comparisons:checks.length,findings,checks,native_invocations:0};
}

function checkFrontierNative47BudgetDelta(I,H){
 const checks=[],findings=[];function ck(name,pass){const r={name,pass:!!pass};checks.push(r);if(!pass)findings.push(r);}function eq(n,a,b){ck(n,H.equal(a,b));}
 const inv=JSON.parse(I.inverse.raw),sdk=JSON.parse(I.SDK.raw),e=inv.edits[0];
 eq("single_exact_region",inv.edits.length,1);eq("zero_branch.old",e.old_text,"  | zero => rfl\n");eq("zero_branch.new",e.new_text,"  | zero => exact Nat.le_refl L\n");
 eq("source.before",inv.before_utf8,I.old_source.raw);eq("source.after",inv.after_utf8,I.source.raw);
 eq("source.exact_reconstruction",I.old_source.raw.slice(0,e.old_start_utf16)+e.new_text+I.old_source.raw.slice(e.old_start_utf16+e.old_text.length),I.source.raw);
 ck("measured_goal",I.diagnostic.raw.includes("⊢ L ≤ L"));ck("measured_relation",I.diagnostic.raw.includes("no @[refl] lemma registered for relation"));
 const row=sdk.contracts.find(r=>r.qualified_name==="Nat.le_refl");ck("SDK.exact_endpoint_present",!!row);
 if(row){eq("SDK.header",row.full_header,"protected theorem Nat.le_refl (n : Nat) : LE.le n n");eq("SDK.complete_declaration",row.full_declaration,"protected theorem Nat.le_refl (n : Nat) : LE.le n n :=\n  Nat.le.refl");}
 eq("driver.literal",inv.driver_utf8,I.driver.raw);eq("public_headers_unchanged",inv.public_headers_changed,false);
 return{schema:"P196_FRONTIER_NATIVE47_BUDGET_MEASURED_DELTA_REVIEW_V1",subject:{source:I.source.pin,driver:I.driver.pin},comparisons:checks.length,findings,checks,assessment:"The only new term is Nat.le_refl L at the exact measured goal L ≤ L. The existing complete body review is retained; no other proof is re-reviewed.",native_invocations:0};
}
