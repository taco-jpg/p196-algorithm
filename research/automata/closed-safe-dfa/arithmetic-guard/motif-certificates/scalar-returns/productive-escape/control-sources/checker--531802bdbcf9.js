function checkScalarAliasChildCurrentRebind(I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=(n,a,b)=>ck(n,H.equal(a,b)),O=I.prior_docs,N=I.current_docs,A=I.prior_API,sub=A.subject;
 const P=JSON.parse(I.authority_records.providers.full_utf8).providers,parents=new Map(I.parents.map(p=>[p.module,p]));
 eq("prior_API_identity",H.textPin(I.prior_API_raw),I.prior_API_pin);eq("prior_peer_identity",H.textPin(I.prior_peer_raw),I.prior_peer_pin);
 const peer=JSON.parse(I.prior_peer_raw);eq("prior_peer_source",peer.subject.source,sub.source);eq("prior_peer_driver",peer.subject.driver,sub.driver);eq("prior_peer_API",peer.subject.API,I.prior_API_pin);eq("prior_peer_closed",peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");eq("prior_peer_findings",peer.findings,[]);
 eq("whole_source_identity",H.textPin(sub.full_source_utf8),sub.source);eq("whole_driver_identity",H.textPin(sub.full_driver_utf8),sub.driver);
 for(const k of Object.keys(O)){eq("prior_document_identity_"+k,H.textPin(I.prior_doc_wrappers[k].full_utf8),I.prior_doc_wrappers[k].pin);eq("prior_document_value_"+k,JSON.parse(I.prior_doc_wrappers[k].full_utf8),O[k]);eq("current_document_identity_"+k,H.textPin(I.current_doc_wrappers[k].full_utf8),I.current_doc_wrappers[k].pin);eq("current_document_value_"+k,JSON.parse(I.current_doc_wrappers[k].full_utf8),N[k]);}
 for(const k of ["DECLARATIONS","TYPES","SDK","ADDITION"])eq("complete_unchanged_document_"+k,N[k],O[k]);
 for(const[k,w]of Object.entries(I.authority_records))eq("authority_whole_"+k,H.textPin(w.full_utf8),I.authority[k]);
 eq("current_provider_count",P.length,198);
 const rat=JSON.parse(I.authority_records.ratification.full_utf8);
 eq("ratified_current_authority",rat.actual_authority,{providers:I.authority.providers,current:I.authority.current,adoption:I.authority.adoption});
 eq("same_graph_module_order",N.CLOSURE.nodes.map(n=>n.module),O.CLOSURE.nodes.map(n=>n.module));
 eq("same_graph_edges",N.CLOSURE.edges,O.CLOSURE.edges);eq("same_standard_edges",N.CLOSURE.standard_edges,O.CLOSURE.standard_edges);eq("same_topological_order",N.CLOSURE.topological_order,O.CLOSURE.topological_order);eq("same_graph_counts",N.CLOSURE.counts,O.CLOSURE.counts);
 eq("closure_current_authority",N.CLOSURE.current_authority,I.authority);
 const nm=new Map(N.CLOSURE.nodes.map(n=>[n.module,n])),om=new Map(O.CLOSURE.nodes.map(n=>[n.module,n]));
 const qrows=N.QUALIFICATION.qualified_imports??N.QUALIFICATION.qualified_parent_rows,prows=N.QUALIFICATION.pending_imports??N.QUALIFICATION.pending_parent_rows;
 eq("qualified_rows_count",qrows.length,N.CLOSURE.counts.qualified_parents);eq("pending_rows_count",prows.length,N.CLOSURE.counts.pending_parents);eq("qualified_authority",N.QUALIFICATION.current_authority,I.authority);
 for(const n of N.CLOSURE.nodes){
  const old=om.get(n.module);eq("whole_source_"+n.module,H.textPin(n.full_source_utf8),n.source);eq("imports_literal_"+n.module,n.imports,old.imports);
  if(n.module===sub.module){eq("own_source_literal",n.source,sub.source);eq("own_complete_source_literal",n.full_source_utf8,sub.full_source_utf8);eq("own_null_object",n.object,null);eq("own_qualification_literal",n.qualification,old.qualification);continue;}
  const parent=parents.get(n.module);
  if(parent){const pa=JSON.parse(parent.API.full_utf8),pp=JSON.parse(parent.peer.full_utf8);eq("parent_API_identity_"+n.module,H.textPin(parent.API.full_utf8),parent.API.pin);eq("parent_peer_identity_"+n.module,H.textPin(parent.peer.full_utf8),parent.peer.pin);eq("parent_peer_status_"+n.module,pp.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");eq("parent_peer_findings_"+n.module,pp.findings,[]);eq("parent_peer_subject_"+n.module,{source:pp.subject.source,driver:pp.subject.driver,API:pp.subject.API},{source:pa.subject.source,driver:pa.subject.driver,API:parent.API.pin});eq("parent_whole_source_"+n.module,n.full_source_utf8,pa.subject.full_source_utf8);eq("parent_source_pin_"+n.module,n.source,pa.subject.source);eq("parent_driver_pin_"+n.module,n.qualification.driver,pa.subject.driver);eq("parent_API_pin_"+n.module,n.qualification.API,parent.API.pin);eq("parent_peer_pin_"+n.module,n.qualification.peer,parent.peer.pin);eq("parent_closure_pin_"+n.module,n.qualification.closure,pa.dependency_closure.document??pa.dependency_closure);ck("parent_remains_pending_"+n.module,n.object===null&&n.qualification.object===null&&n.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");eq("pending_qualification_row_"+n.module,prows.find(r=>r.module===n.module),n.qualification);
  }else{const i=P.findIndex(p=>p.module===n.module),p=P[i],q=qrows.find(r=>r.module===n.module);ck("accepted_module_found_"+n.module,i>=0&&!!q);eq("accepted_whole_scope_"+n.module,q.complete_provider_record??q.complete_original_scope,p);eq("accepted_source_literal_"+n.module,n.source,old.source);eq("accepted_object_literal_"+n.module,n.object,old.object);eq("accepted_source_current_"+n.module,n.source,p.source);eq("accepted_object_current_"+n.module,n.object,p.object);eq("accepted_qualified_row_"+n.module,q.qualification,n.qualification);eq("accepted_index_"+n.module,n.qualification.provider_index,i);eq("accepted_authority_"+n.module,n.qualification.authority,I.authority.providers);eq("accepted_status_"+n.module,n.status,"QUALIFIED_ACTUAL198");}
 }
 eq("pending_closure_rows",N.CLOSURE.reviewed_pending_parents,prows);
 eq("all_contract_names_literal",N.CONTRACTS.contracts.map(r=>r.qualified_name),O.CONTRACTS.contracts.map(r=>r.qualified_name));
 eq("contracts_authority",N.CONTRACTS.current_authority,I.authority);
 for(const s of N.CONTRACTS.whole_sources){const n=nm.get(s.module);eq("contract_owner_pin_"+s.module,s.source,n.source);eq("contract_owner_whole_"+s.module,s.full_source_utf8,n.full_source_utf8);}
 for(let i=0;i<N.CONTRACTS.contracts.length;i++){const r=N.CONTRACTS.contracts[i],old=O.CONTRACTS.contracts[i],n=nm.get(r.module),name=r.qualified_name;eq("literal_public_header_"+name,r.full_header,old.full_header);eq("contract_source_"+name,r.source,n.source);eq("contract_whole_extent_"+name,n.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq("contract_start_byte_"+name,r.source_start_byte,H.textPin(n.full_source_utf8.slice(0,r.source_start_utf16)).bytes);eq("contract_end_byte_"+name,r.source_end_byte,H.textPin(n.full_source_utf8.slice(0,r.source_end_utf16)).bytes);eq("contract_header_digest_"+name,r.header_identity,H.textPin(r.full_header));eq("contract_declaration_digest_"+name,r.declaration_identity,H.textPin(r.full_declaration));eq("contract_qualification_"+name,r.current_qualification,n.qualification);}
 for(const r of N.REUSE.literal_private_adapters??[]){
  const n=nm.get(r.donor_module??r.module),d=H.contractDeclarations(n.full_source_utf8).find(d=>d.name===r.name),t=H.contractDeclarations(sub.full_source_utf8).find(d=>d.name===r.name),old=O.REUSE.literal_private_adapters.find(x=>x.name===r.name);
  eq("copied_donor_source_"+r.name,r.donor_source??r.source,n.source);eq("copied_donor_header_"+r.name,r.full_header,d.full_header);eq("copied_whole_donor_body_"+r.name,r.full_declaration,d.full_declaration);eq("copied_target_header_"+r.name,r.full_header,t.full_header);eq("copied_target_body_"+r.name,r.full_declaration,t.full_declaration);eq("copied_adapter_body_literal_"+r.name,r.full_declaration,old.full_declaration);eq("copied_current_qualification_"+r.name,r.donor_qualification??r.current_donor_qualification,n.qualification);
 }
 eq("external_donor_citations_literal",N.REUSE.external_literal_private_adapters??[],O.REUSE.external_literal_private_adapters??[]);
 eq("new_private_helpers_literal",N.REUSE.new_private_helpers??[],O.REUSE.new_private_helpers??[]);
 eq("adapted_fragments_literal",N.REUSE.adapted_fragments??[],O.REUSE.adapted_fragments??[]);
 for(const r of N.REUSE.direct_public_uses??[]){const c=N.CONTRACTS.contracts.find(c=>c.qualified_name===r.qualified_name);ck("direct_supplier_present_"+r.qualified_name,!!c);eq("direct_supplier_source_"+r.qualified_name,r.source,c.source);eq("direct_supplier_header_"+r.qualified_name,r.full_header,c.full_header);if(r.full_declaration)eq("direct_supplier_body_"+r.qualified_name,r.full_declaration,c.full_declaration);if(r.declaration_identity)eq("direct_supplier_digest_"+r.qualified_name,r.declaration_identity,c.declaration_identity);if(r.contract)eq("direct_contract_pointer_"+r.qualified_name,r.contract.document,I.current_doc_wrappers.CONTRACTS.pin);}
 eq("work_current_authority",N.WORK.current_authority,I.authority);eq("work_pending_bindings",N.WORK.current_parent_bindings,prows);
 ck("source_only_binding",I.binding.source_and_driver_literal===true&&I.binding.source_amendments===0&&I.binding.driver_amendments===0);
 eq("prior_snapshot_API",I.binding.prior_API,I.prior_API_pin);eq("prior_snapshot_peer",I.binding.prior_peer,I.prior_peer_pin);
 if(I.binding.original_native38_status){
  const w=I.binding.original_native38_status,u=JSON.parse(w.full_utf8);
  eq("native38.uninvoked_whole_record",H.textPin(w.full_utf8),w.pin);
  eq("native38.uninvoked_module",u.module,sub.module);
  eq("native38.uninvoked_source",u.source,sub.source);
  eq("native38.uninvoked_status",u.status,"EXPLICIT_UNINVOKED");
  eq("native38.uninvoked_compiler_calls",u.compiler_invocations,0);
  eq("native38.blocked_imports_retained",u.blocked_imports,I.binding.blocked_imports);
 }
 return {schema:"P196_SCALAR_DESCENDANT_CURRENT_PARENT_REBIND_CHECKS_V1",status:checks.every(x=>x.ok)?"ALL_CHECKS_PASS":"FINDINGS",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),scope:"Narrow metadata and literal-body transfer atop the preserved distinct whole mathematical peer; no mathematical endpoint reproof or native execution.",execution:{native:0,source_type:0,provider:0,original_endpoints:0,refs:0}};
}