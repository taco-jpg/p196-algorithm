function reviewScalarAliasPrefix(P,I,H){
 const C=[],eq=(n,a,b)=>C.push({name:n,ok:H.equal(a,b)}),ck=(n,b)=>C.push({name:n,ok:b===true});
 const A=JSON.parse(P.API.full_utf8),D=I.docs.DECLARATIONS,T=I.docs.TYPES,K=I.docs.CONTRACTS,S=I.docs.SDK,G=I.docs.CLOSURE,Q=I.docs.QUALIFICATION;
 const M=JSON.parse(P.MAP.full_utf8),AP=JSON.parse(P.APPEND.full_utf8),IX=JSON.parse(P.INDEX.full_utf8),BR=JSON.parse(P.BODY.full_utf8);
 for(const [k,w]of Object.entries(P.documents))eq("independent.whole."+k,H.textPin(w.full_utf8),w.pin);
 eq("API.whole",H.textPin(P.API.full_utf8),P.API.pin);
 eq("API.subject.source",A.subject.source,I.subject.source);eq("API.subject.driver",A.subject.driver,I.subject.driver);
 eq("API.subject.module",A.subject.module,I.subject.module);eq("API.full_source",A.subject.full_source_utf8,I.source.full_utf8);eq("API.full_driver",A.subject.full_driver_utf8,I.driver.full_utf8);
 eq("API.status",A.status,"SOURCE_ONLY_UNCOMPILED");
 const selectors={complete_declarations:["DECLARATIONS","declarations"],used_defining_contracts:["CONTRACTS","contracts"],standard_library_contracts:["SDK","contracts"]};
 for(const[k,[role,path]]of Object.entries(selectors)){eq("API.selector."+k+".pin",A[k].document,I.document_pins[role]);eq("API.selector."+k+".path",A[k].path,[path]);}
 for(const[k,role]of Object.entries({full_type_packet:"TYPES",dependency_closure:"CLOSURE",current_qualification:"QUALIFICATION",literal_reuse:"REUSE",whole_addition:"ADDITION",WORK:"WORK"}))eq("API."+k,A[k],I.document_pins[role]);
 eq("API.own_declarations",A.own_declarations,D.declarations);eq("API.public_types",A.public_types,T.types);eq("API.driver.source",A.complete_public_type_driver.source,I.subject.driver);
 eq("API.driver.whole",A.complete_public_type_driver.full_driver_utf8,I.driver.full_utf8);eq("API.driver.types",A.complete_public_type_driver.types,T.types);eq("API.driver.audits",A.complete_public_type_driver.audits,T.ordered_axiom_audits);
 eq("API.ordered_audits",A.ordered_axiom_audits,T.ordered_axiom_audits);eq("API.audit_commands",A.source_axiom_commands,T.ordered_axiom_audits.map(n=>"#print axioms "+n));
 eq("API.direct_contracts",A.direct_defining_contracts,K.contracts);
 for(const[i,t]of T.types.entries())eq("API.proof_interface."+i,A.proof_interfaces[i],{qualified_name:t.qualified_name,full_header:t.complete_source_type,full_imported_type:t.complete_imported_type});
 eq("API.current_authority",A.current_authority,I.authority);eq("API.pending_parent_imports",A.parents,[]);
 eq("API.body_peer",A.whole_body_review,P.BODY.pin);eq("API.source_packet",A.source_packet,P.documents.SOURCE_PACKET.pin);
 eq("API.static_checker",A.static_checks.checker,P.documents.AUTHOR_CHECKER.pin);eq("API.static_inputs",A.static_checks.inputs,P.documents.AUTHOR_INPUTS.pin);
 eq("API.static_checks",A.static_checks.checks,P.documents.AUTHOR_CHECKS.pin);eq("API.static_helper",A.static_checks.hash_helper,P.documents.AUTHOR_HELPER.pin);
 eq("API.static_count",A.static_checks.comparisons,1388);eq("API.static_findings",A.static_checks.findings,[]);
 eq("body.source",BR.subject.source,I.subject.source);eq("body.driver",BR.subject.driver,I.subject.driver);eq("body.count",BR.comparisons,68);eq("body.topics",BR.mathematical_topics.length,8);eq("body.findings",BR.findings,[]);
 const providers=JSON.parse(I.authority_records.providers.full_utf8).providers;
 for(const n of G.nodes.filter(n=>n.module!==I.subject.module)){
  const j=providers.findIndex(r=>r.module===n.module);ck("actual_owner."+n.module+".found",j>=0);
  if(j>=0){eq("actual_owner."+n.module+".source",n.source,providers[j].source);eq("actual_owner."+n.module+".object",n.object,providers[j].object);eq("actual_owner."+n.module+".index",n.qualification.provider_index,j);eq("actual_owner."+n.module+".path",n.qualification.path,"providers["+j+"]");}
 }
 eq("cone.qualified39",G.nodes.filter(n=>n.status==="QUALIFIED_ACTUAL195").length,39);eq("cone.total40",G.nodes.length,40);eq("cone.pending0",Q.pending_imports,[]);
 for(const r of K.contracts){ck("public_contract."+r.qualified_name,!/^\s*private\b/.test(r.full_header));const o=K.whole_sources.find(o=>o.module===r.module);eq("public_contract."+r.qualified_name+".literal",o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);}
 for(const r of S.contracts){
  const o=S.whole_sources.find(o=>o.module===r.module),before=o.full_source_utf8.slice(0,r.source_start_utf16),line=before.slice(before.lastIndexOf("\n")+1),prev=before.trimEnd().split("\n").slice(-1)[0];
  ck("SDK.leading_attributes."+r.qualified_name,!line.includes("@[")&&(!/^\s*@\[[^\n]+\]\s*$/.test(prev)||r.full_header.trimStart().startsWith("@[")));
  eq("SDK.whole_header."+r.qualified_name,o.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length),r.full_header);
 }
 for(const[k,n]of Object.entries({declarations:12,private_declarations:10,public_declarations:2,full_public_types:2,axiom_audits:2,project_contracts:16,whole_project_suppliers:5,SDK_contracts:24,whole_SDK_sources:8,literal_qualified_private_donors:4,literal_source_only_private_donors:4,qualified_parents:39,pending_parents:0,closure_modules:40}))eq("API.count."+k,A.counts[k],n);
 eq("INDEX.source",IX.subject.source,I.subject.source);eq("INDEX.driver",IX.subject.driver,I.subject.driver);eq("INDEX.API",IX.subject.API,P.API.pin);eq("MAP.index",M.index,P.INDEX.pin);eq("APPEND.main",AP.main_map,P.MAP.pin);
 const rows=[...M.placements,...AP.placements];eq("delivery.count",rows.length,27);eq("delivery.unique_paths",new Set(rows.map(r=>r.path)).size,27);
 for(const r of rows){const raw=P.payloads[r.git_blob];ck("delivery.present."+r.path,typeof raw==="string");if(typeof raw==="string")eq("delivery.hash."+r.path,H.textPin(raw),{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256});ck("delivery.root."+r.path,r.path.startsWith(M.root+"/"));}
 for(const[path,pin]of Object.entries(IX.documents)){const r=rows.find(r=>r.path===M.root+"/"+path);ck("INDEX.placement."+path,!!r);if(r)eq("INDEX.pin."+path,{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256},pin);}
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("API.no_execution."+k,A[k],0);
 return{schema:"P196_SCALAR_ALIAS_PREFIX_DISTINCT_COMPLETE_JOIN_V1",subject:{module:I.subject.module,source:I.subject.source,driver:I.subject.driver,API:P.API.pin},comparisons:C.length,checks:C,findings:C.filter(r=>!r.ok),native_invocations:0,source_compiler_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0};
}

function reviewScalarAliasPrefixFromBlobs(M,R,H){
 const wrap=p=>{const full_utf8=R[p.git_blob];if(typeof full_utf8!=="string"||!H.equal(H.textPin(full_utf8),p))throw Error("Unresolved exact blob "+p.git_blob);return{pin:p,full_utf8};};
 const P={API:wrap(M.API),MAP:wrap(M.MAP),APPEND:wrap(M.APPEND),INDEX:wrap(M.INDEX),BODY:wrap(M.BODY),documents:{},payloads:{}};
 for(const[k,p]of Object.entries(M.documents))P.documents[k]=wrap(p);
 for(const r of M.payloads)P.payloads[r.pin.git_blob]=wrap(r.pin).full_utf8;
 const I=JSON.parse(wrap(M.author_input).full_utf8);
 return reviewScalarAliasPrefix(P,I,H);
}
