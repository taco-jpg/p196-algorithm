function checkInfiniteCoreCurrentAPI(V,H){
 const checks=[],findings=[],eq=(a,b,label)=>{const pass=H.equal(a,b);checks.push({label,pass});if(!pass)findings.push({label,pass});},ok=(v,l)=>eq(!!v,true,l);
 for(const k of ["API","packet_input","author_checks","reproduction"])eq(H.textPin(V[k].raw),V[k].pin,"whole "+k);
 const A=JSON.parse(V.API.raw),I=JSON.parse(V.packet_input.raw),R=JSON.parse(V.author_checks.raw),rep=JSON.parse(V.reproduction.raw);
 const D=Object.fromEntries(Object.entries(I.documents).map(([k,w])=>[k,JSON.parse(w.raw)]));
 const P=JSON.parse(I.authority.providers.raw),C=JSON.parse(I.authority.current.raw),J=D.PARENT_JOIN,PP=JSON.parse(J.parent.full_peer_utf8),PA=JSON.parse(I.parent.API.raw);
 eq(A.subject.module,I.subject.module,"subject module");eq(A.subject.source,I.source.pin,"subject source");eq(A.subject.driver,I.driver.pin,"subject driver");
 eq(A.subject.full_source_utf8,I.source.raw,"subject complete source");eq(A.full_source_utf8,I.source.raw,"top complete source");eq(A.subject.full_driver_utf8,I.driver.raw,"subject complete driver");
 eq(A.own_declarations,D.DECLARATIONS.declarations,"all five complete declarations");eq(A.public_types,D.TYPES.types,"both complete full types");
 eq(A.complete_public_type_driver.source,I.driver.pin,"driver source");eq(A.complete_public_type_driver.full_driver_utf8,I.driver.raw,"complete driver bytes");
 eq(A.complete_public_type_driver.types,D.TYPES.types,"driver full types");eq(A.complete_public_type_driver.audits,D.TYPES.ordered_type_axiom_audits,"driver ordered audits");
 eq(A.ordered_axiom_audits,D.TYPES.ordered_type_axiom_audits,"API audits");eq(A.source_axiom_commands,D.TYPES.ordered_source_axiom_audits,"source audits");
 const refs=[["complete_declarations",["document"],"DECLARATIONS"],["full_type_packet",[],"TYPES"],["used_defining_contracts",["document"],"CONTRACTS"],["direct_defining_contracts",["document"],"CONTRACTS"],["standard_library_contracts",["document"],"SDK"],["dependency_closure",[],"CLOSURE"],["current_qualification",[],"QUALIFICATION"],["current_pending_parent_review_join",[],"PARENT_JOIN"],["whole_addition",[],"ADDITION"],["literal_reuse",[],"REUSE"],["source_packet",[],"WORK"],["WORK",[],"WORK"]];
 for(const [field,path,role]of refs){let p=A[field];for(const k of path)p=p[k];eq(p,I.documents[role].pin,"referenced packet "+field);}
 for(const [f,path]of [["complete_declarations","declarations"],["used_defining_contracts","contracts"],["direct_defining_contracts","contracts"],["standard_library_contracts","contracts"]])eq(A[f].path,path,"selector "+f);
 eq(A.current_authority,Object.fromEntries(Object.entries(I.authority).map(([k,w])=>[k,w.pin])),"exact actual221 authority");eq(A.current_authority.providers.git_blob,"29bdf4142ef17a0a0ac3716610dd4da6625c32fb","provider221 identity");eq(P.providers.length,221,"actual221 rows");eq(C.count,1171,"actual1171 exclusions");
 ok(!P.providers.some(r=>r.source.git_blob===I.source.pin.git_blob||r.module===I.subject.module),"own not admitted");ok(!C.excluded_source_ids.includes(I.source.pin.git_blob),"own source unconsumed");
 const pending=D.CLOSURE.nodes.filter(n=>n.status==="REVIEWED_PENDING_NATIVE"),qualified=D.CLOSURE.nodes.filter(n=>n.status==="QUALIFIED_ACTUAL221");
 eq(pending.length,1,"sole pending import");eq(qualified.length,41,"qualified41 imports");
 for(const n of qualified){const row=P.providers[n.qualification.provider_index];eq(n.qualification.full_provider_row,row,"whole provider "+n.module);eq(n.source,row.source,"source "+n.module);eq(n.object,row.object,"object "+n.module);}
 const pn=pending[0];eq(pn.module,"P196.OriginalMotifBoundedRightRecurrence","pending module");eq(pn.source.git_blob,"a39dbe03a926d3bf9f60039352d5f9df3203a8a6","pending source");
 ok(!P.providers.some(r=>r.source.git_blob===pn.source.git_blob||r.module===pn.module),"pending parent not admitted");ok(!C.excluded_source_ids.includes(pn.source.git_blob),"pending parent unconsumed");
 eq(J.parent.current_full_peer.git_blob,"4664e0ab4b1068e3aa41de11ac88f5d7fda5fa1e","current complete parent peer");eq(H.textPin(J.parent.full_peer_utf8),J.parent.current_full_peer,"whole parent review");
 eq(PP.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE","parent review status");eq(PP.subject.source,pn.source,"parent peer source");eq(PP.subject.driver,PA.subject.driver,"parent peer driver");eq(PP.subject.API,I.parent.API.pin,"parent peer API");eq(PP.findings,[],"parent peer findings");
 const declared=A.parents.find(p=>p.module===pn.module);eq(declared.source,pn.source,"API pending source");eq(declared.source_API,I.parent.API.pin,"API pending API");eq(declared.source_peer,J.parent.current_full_peer,"API exact parent peer");eq(declared.object,null,"pending object absent");eq(declared.status,"REVIEWED_PENDING_NATIVE","pending state");
 for(const p of A.parents.filter(p=>p.module!==pn.module)){const row=P.providers.find(r=>r.module===p.module);eq(p.source,row.source,"direct qualified source");eq(p.object,row.object,"direct qualified object");eq(p.source_API,row.source_API,"direct qualified API");}
 eq(A.standard_library_contracts.additional_exact_alias_referent,J.SDK_alias_referent.document,"SDK alias companion");
 const SC=JSON.parse(J.SDK_alias_referent.full_document_utf8).additional_contract,SO=D.SDK.whole_sources.find(o=>o.module===SC.module);
 eq(SC.qualified_name,"List.length_eq_zero_iff","alias referent name");eq(SC.source,SO.source,"alias owner");eq(SO.full_source_utf8.slice(SC.source_start_utf16,SC.source_end_utf16),SC.full_declaration,"whole alias referent");
 for(const g of D.SDK.generated_declaration_bindings)for(const owner of g.owners||[g.owner])ok(D.SDK.contracts.some(c=>c.name===owner||c.qualified_name===owner),"generated owner "+owner);
 eq(A.whole_body_review,I.body_review.pin,"retained whole-body review");eq(A.preventive_body_companion,I.body_companion.pin,"preventive companion");eq(A.history.source_inverse,I.inverse.pin,"two-site whole inverse");eq(A.history.driver_literal,true,"driver literal");eq(A.history.all_public_headers_literal,true,"public headers literal");
 const iv=JSON.parse(I.inverse.raw);eq(iv.after.pin,I.source.pin,"inverse current source");eq(iv.driver.pin,I.driver.pin,"inverse driver");eq(iv.regions.length,2,"two sequencing edits");
 eq(A.static_checks.inputs,V.packet_input.pin,"complete check input");eq(A.static_checks.checks,V.author_checks.pin,"complete checks");eq(R.comparison_count,1960,"author1960");eq(R.findings,[],"author no findings");eq(rep.status,"AUTHOR_CHECKS_REPRODUCED_BYTE_IDENTICALLY","independent replay");
 eq(A.counts,{declarations:5,private_declarations:3,public_declarations:2,full_public_types:2,axiom_audits:2,project_contracts:21,whole_project_suppliers:8,SDK_contracts:33,additional_SDK_alias_referents:1,whole_SDK_sources:8,generated_SDK_bindings:4,literal_private_adapters:1,new_private_helpers:2,qualified_parents:41,pending_parents:1,own:1,closure_modules:43},"complete counts");
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq(A[k],0,"no execution "+k);
 eq(A.findings,[],"API no findings");
 ok(A.mathematical_scope.includes("CORE returns")&&A.mathematical_scope.includes("synthetic terminal gain"),"precise core recurrence");
 ok(A.proof_interfaces.includes("No original cap bound, original Frame return, or original added-field equality is inferred."),"no stronger original return");
 ok(A.proof_interfaces.includes("No represented-word equality, safety, or actual196 ancestry is transferred."),"no ancestry transfer");
 return {schema:"P196_RUNTIME_INFINITE_CORE_CURRENT_API_JOIN_RESULT_V1",status:findings.length?"FINDINGS":"CLOSED_COMPLETE_CURRENT_SOURCE_TYPE_API_JOIN",subject:{module:I.subject.module,source:I.source.pin,driver:I.driver.pin,API:V.API.pin},comparison_count:checks.length,checks,findings,retained_author_comparisons:1960,actual_native_invocations:0};
}