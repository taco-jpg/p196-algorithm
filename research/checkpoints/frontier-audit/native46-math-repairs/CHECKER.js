function checkFrontierNative46RepairAPI(J,H){
 const checks=[],eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)throw Error("Repair API join: "+name);},ok=(name,v)=>eq(name,!!v,true);
 const I=J.metadata,A=JSON.parse(J.API.raw),C=Object.fromEntries(Object.entries(I.current_components).map(([k,w])=>[k,JSON.parse(w.raw)]));
 const oldAPI=JSON.parse(I.old_API.raw),types=C.TYPES.types,names=types.map(t=>t.qualified_name);
 for(const [k,w]of Object.entries({API:J.API,author_checker:J.author_checker,author_checks:J.author_checks,author_parts:J.author_parts})){ok(k+".whole",w&&typeof w.raw==="string");eq(k+".identity",H.textPin(w.raw),w.pin);}
 const subject={module:I.module,source:I.source.pin,driver:I.driver.pin};
 eq("API.subject",A.subject,subject);eq("API.source",A.source,I.source.pin);eq("API.driver",A.driver,I.driver.pin);
 eq("API.module",A.module,I.module);eq("API.namespace",A.namespace,I.module);
 eq("API.status",A.status,"SOURCE_ONLY_UNCOMPILED");eq("API.findings",A.findings,[]);
 eq("API.full_source",A.full_source_utf8,I.source.raw);
 eq("API.complete_declarations.pin",A.complete_declarations.document,I.current_components.DECLS.pin);
 eq("API.complete_declarations.rows",A.complete_declarations.complete_declarations,C.DECLS.declarations);
 eq("API.own_declarations",A.own_declarations,C.DECLS.declarations);
 eq("API.full_type_packet",A.full_type_packet,I.current_components.TYPES.pin);
 eq("API.public_types",A.public_types,types);
 eq("API.public_headers",A.public_headers,types.map(t=>({name:t.name,qualified_name:t.qualified_name,complete_source_header:t.complete_source_header})));
 eq("API.driver.source",A.complete_public_type_driver.source,I.driver.pin);
 eq("API.driver.full",A.complete_public_type_driver.full_driver_utf8,I.driver.raw);
 eq("API.driver.rows",A.complete_public_type_driver.types,types);
 eq("API.driver.counts",[A.complete_public_type_driver.type_count,A.complete_public_type_driver.audit_count],[2,2]);
 for(const key of ["ordered_axiom_audits","ordered_source_axiom_audits","ordered_type_axiom_audits"])eq("API."+key,A[key],names);
 eq("API.driver.audits",A.complete_public_type_driver.ordered_axiom_audits,names);
 const sourceAudits=[...H.maskLean(I.source.raw).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(r=>r[1]);
 const driverAudits=[...H.maskLean(I.driver.raw).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(r=>r[1]);
 eq("current source audits literal",sourceAudits,names);eq("current driver audits literal",driverAudits,names);
 for(const [i,t]of types.entries()){
  const prior=oldAPI.public_types[i],d=C.DECLS.declarations.find(d=>d.name===t.name);
  eq("public literal full header "+i,t.complete_source_header,prior.complete_source_header);
  eq("public literal full type "+i,t.complete_source_type,prior.complete_source_type);
  eq("public literal imported type "+i,t.complete_imported_type,prior.complete_imported_type);
  eq("public literal imported example "+i,t.complete_imported_example,prior.complete_imported_example);
  eq("public current provenance "+i,t.source,I.source.pin);
  eq("public full header source slice "+i,I.source.raw.slice(t.source_start_utf16,t.source_start_utf16+t.complete_source_header.length),t.complete_source_header);
  eq("public current header versus declaration "+i,t.complete_source_header,d.full_header);
  eq("public full type identity "+i,H.textPin(t.complete_source_type),t.type_identity);
  eq("public example identity "+i,H.textPin(t.complete_imported_example),t.example_identity);
  eq("public actual driver range "+i,I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
 }
 eq("API.contracts.pin",A.used_defining_contracts.document,I.current_components.CONTRACTS.pin);
 eq("API.contracts.rows",A.used_defining_contracts.complete_contracts,C.CONTRACTS.contracts);
 eq("API.contracts.owners",A.used_defining_contracts.whole_owners,C.CONTRACTS.whole_sources.map(o=>({module:o.module,source:o.source})));
 eq("API.contracts.counts",A.used_defining_contracts.counts,C.CONTRACTS.counts);
 eq("API.SDK.pin",A.standard_library_contracts.document,I.current_components.SDK.pin);
 eq("API.SDK.rows",A.standard_library_contracts.complete_contracts,C.SDK.contracts);
 eq("API.SDK.owners",A.standard_library_contracts.whole_official_owners,C.SDK.whole_sources.map(o=>({module:o.module,source:o.source,official_url:o.official_url})));
 eq("API.SDK.generated",A.standard_library_contracts.generated_declaration_bindings,C.SDK.generated_declaration_bindings);
 eq("API.SDK.counts",A.standard_library_contracts.counts,C.SDK.counts);
 eq("API.SDK.release",A.standard_library_contracts.release,"Lean v4.19.0");
 for(const g of C.SDK.generated_declaration_bindings||[]){
  if("contract_index"in g){
   const r=C.SDK.contracts.find(r=>r.index===g.contract_index);
   ok("generated exact row "+g.name,!!r);
   eq("generated owner "+g.name,r.qualified_name,g.owner);
   eq("generated source "+g.name,r.source,g.source);
   eq("generated whole owner header "+g.name,r.full_header,g.owner_header);
  }else{
   const owners=g.owners||[g.owner];
   for(const owner of owners)ok("generated group whole owner "+owner,C.SDK.contracts.some(r=>r.qualified_name===owner));
   for(const name of g.names)ok("generated group member "+name,owners.some(owner=>name===owner||name.startsWith(owner+".")));
  }
 }
 eq("API.closure",A.dependency_closure,I.current_components.CLOSURE.pin);
 eq("API.qualification",A.current_qualification,I.current_components.QUALIFICATION.pin);
 const authority=Object.fromEntries(Object.entries(I.authority_documents).map(([k,w])=>[k.toLowerCase(),w.pin]));
 eq("API.historical225authority",A.current_authority,authority);
 eq("API.closure225authority",C.CLOSURE.current_authority,authority);
 eq("API.parents",A.parents,C.CLOSURE.reviewed_pending_parents);
 eq("API.reuse",A.literal_reuse,I.current_components.REUSE.pin);
 eq("API.source_packet",A.source_packet,I.current_components.WORK.pin);eq("API.WORK",A.WORK,I.current_components.WORK.pin);
 eq("API.counts",{declarations:A.counts.declarations,private_declarations:A.counts.private_declarations,public_types:A.counts.public_types,source_axiom_audits:A.counts.source_axiom_audits,imported_type_axiom_audits:A.counts.imported_type_axiom_audits,project_contracts:A.counts.project_contracts,SDK_contracts:A.counts.SDK_contracts,dependency_nodes:A.counts.dependency_nodes,qualified_actual225:A.counts.qualified_actual225,pending_imports:A.counts.pending_imports},{declarations:C.DECLS.declarations.length,private_declarations:C.DECLS.declarations.filter(d=>d.private).length,public_types:2,source_axiom_audits:2,imported_type_axiom_audits:2,project_contracts:C.CONTRACTS.contracts.length,SDK_contracts:C.SDK.contracts.length,dependency_nodes:C.CLOSURE.nodes.length,qualified_actual225:C.CLOSURE.counts.qualified,pending_imports:C.CLOSURE.counts.pending});
 const st=A.static_checks,ar=JSON.parse(J.author_checks.raw),parts=JSON.parse(J.author_parts.raw);
 eq("API.checker",st.checker,J.author_checker.pin);eq("API.checker_entry",st.entry,"checkNative46MathRepair(I,H)");
 eq("API.helper",st.helper.pin,I.helper.pin);
 eq("API.static_input",st.input,parts.whole);eq("API.input_parts",st.input_parts,J.author_parts.pin);
 eq("API.static_result",st.checks,J.author_checks.pin);eq("API.static_comparisons",st.comparisons,ar.comparison_count);eq("API.static_findings",st.findings,[]);
 eq("API.measured.kind",A.measured_repair.kind,"EXACT_NATIVE46_REJECTION_REPAIR");
 const er={original_source:I.old_source.pin,original_API:I.old_API.pin,original_stdout:I.evidence.stdout.pin,original_receipt:I.evidence.receipt.pin,original_qualified_receipt:I.evidence.qualified_receipt.pin,original_consumption:I.evidence.consumed.pin,evidence_binding:I.current_components.BINDING.pin,whole_source_inverse:I.evidence.source_inverse.pin};
 for(const[k,p]of Object.entries(er))eq("API.measured."+k,A.measured_repair[k],p);
 eq("API.measured.literal_scope",[A.measured_repair.changed_regions,A.measured_repair.public_header_changes,A.measured_repair.driver_changes,A.measured_repair.fresh_source_compiler_invocations],[2,0,0,0]);
 eq("API.history.document",A.history.document,I.current_components.HISTORY.pin);
 eq("API.history.original_API",A.history.original_API,I.old_API.pin);
 eq("API.history.previous_components",A.history.complete_original_components,Object.fromEntries(["DECLS","TYPES","CONTRACTS","SDK","CLOSURE","QUALIFICATION","REUSE","WORK"].map(k=>[k,I.previous_components[k].pin])));
 if(I.previous_components.HISTORY){eq("previous historical document via whole old API",oldAPI.history.document,I.previous_components.HISTORY.pin);eq("previous historical document via complete inverse index",JSON.parse(I.metadata_inverse_index.raw).entries.find(r=>r.component==="HISTORY").before,I.previous_components.HISTORY.pin);}
 eq("API.history.complete_inverse_index",A.history.complete_metadata_inverse_index,I.metadata_inverse_index.pin);
 eq("API.history.metadata_builder",A.history.metadata_builder,I.metadata_builder.pin);
 eq("API.retained_whole_peer",A.retained_whole_source_type_API_peer,I.evidence.prior_peer.pin);
 eq("API.measured_body_peer",A.distinct_measured_source_type_peer,I.evidence.body_peer.pin);
 eq("API.pending_current_peer",A.distinct_current_API_peer,{status:"PENDING_ADDITIVE_DISTINCT_CURRENT_API_JOIN",record:null,retained_whole_peer:I.evidence.prior_peer.pin,measured_body_peer:I.evidence.body_peer.pin});
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","original_endpoint_requests","ref_mutations"])eq("API.zero."+k,A[k],0);
 ok("frozen qualification225 explicit",A.qualification_scope.includes("actual225"));
 ok("later229 additive qualification explicit",A.qualification_scope.includes("Actual229")&&A.qualification_scope.includes("additively"));
 eq("public_driver_unchanged",I.driver.raw,oldAPI.complete_public_type_driver.full_driver_utf8);
 return{schema:"P196_FRONTIER_NATIVE46_REPAIR_FINAL_API_JOIN_V1",status:"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE",subject:{...subject,API:J.API.pin},comparisons:checks.length,checks,findings:[],scope:"Exact current API projections and generated SDK owners atop the retained whole review and measured body peer; no new body research, source amendment, compilation or authority promotion.",execution:{native:0,source_compiler:0,imported_driver:0,observer:0,adopter:0,original_endpoints:0,refs:0}};
}
function checkFrontierNative46RepairInverse(J,H){
 const I=J.metadata,A=J.API,W=J.API_inverse,iv=JSON.parse(W.raw),ixW=J.final_inverse_index,ix=JSON.parse(ixW.raw),oldix=JSON.parse(I.metadata_inverse_index.raw);
 const checks=[],eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)throw Error("Repair inverse join: "+name);};
 eq("API inverse complete wrapper",H.textPin(W.raw),W.pin);
 eq("API inverse before",iv.before,I.old_API.pin);eq("API inverse after",iv.after,A.pin);
 eq("API inverse whole before",iv.full_before_utf8,I.old_API.raw);eq("API inverse whole after",iv.full_after_utf8,A.raw);
 eq("API inverse before identity",H.textPin(iv.full_before_utf8),iv.before);eq("API inverse after identity",H.textPin(iv.full_after_utf8),iv.after);
 eq("API inverse original source",iv.original_source,I.old_source.pin);eq("API inverse current source",iv.current_source,I.source.pin);
 eq("API inverse unchanged driver",iv.unchanged_driver,I.driver.pin);eq("API inverse source inverse",iv.source_inverse,I.evidence.source_inverse.pin);
 eq("final index identity",H.textPin(ixW.raw),ixW.pin);
 eq("final eleven inverse count",[ix.count,ix.entries.length],[11,11]);
 eq("all original ten inverse rows retained",ix.entries.slice(0,10),oldix.entries);
 eq("final index retains old ten-document index",ix.retained_ten_document_index,I.metadata_inverse_index.pin);
 eq("final index source inverse",ix.source_inverse,I.evidence.source_inverse.pin);
 const r=ix.entries[10];
 eq("last inverse component",r.component,"API");eq("last inverse before",r.before,I.old_API.pin);eq("last inverse after",r.after,A.pin);eq("last inverse identity",r.inverse,W.pin);
 return{schema:"P196_FRONTIER_NATIVE46_REPAIR_FINAL_INVERSE_JOIN_V1",subject:{module:I.module,source:I.source.pin,driver:I.driver.pin,API:A.pin},API_inverse:W.pin,final_index:ixW.pin,comparisons:checks.length,checks,findings:[],source_changes:0,native_invocations:0};
}
