function buildScalarChildCurrentDocuments(prior,api,parents,authority,authorityRecords,H) {
 const N=JSON.parse(JSON.stringify(prior.docs)),P=JSON.parse(authorityRecords.providers.full_utf8).providers,pm=new Map(parents.map(p=>[p.module,p]));
 for(const n of N.CLOSURE.nodes){
  if(n.module===api.subject.module)continue;
  const p=pm.get(n.module);
  if(p){const a=JSON.parse(p.API.full_utf8);n.source=a.subject.source;n.full_source_utf8=a.subject.full_source_utf8;n.status="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE";n.object=null;n.qualification={status:n.status,module:n.module,source:n.source,driver:a.subject.driver,API:p.API.pin,peer:p.peer.pin,closure:a.dependency_closure.document??a.dependency_closure,object:null};}
  else {const i=P.findIndex(r=>r.module===n.module);if(i<0||!H.equal(P[i].source,n.source)||!H.equal(P[i].object,n.object))throw Error("qualified supplier mismatch "+n.module);n.status="QUALIFIED_ACTUAL198";n.qualification={...n.qualification,status:n.status,authority:authority.providers,path:"providers["+i+"]",provider_index:i,module:n.module,source:n.source,object:n.object};}
  if(!H.equal(H.textPin(n.full_source_utf8),n.source))throw Error("whole source mismatch "+n.module);
 }
 N.CLOSURE.current_authority=authority;
 N.CLOSURE.reviewed_pending_parents=N.CLOSURE.nodes.filter(n=>pm.has(n.module)).map(n=>n.qualification);
 const nm=new Map(N.CLOSURE.nodes.map(n=>[n.module,n]));
 N.QUALIFICATION.current_authority=authority;
 N.QUALIFICATION.qualified_imports=N.CLOSURE.nodes.filter(n=>n.status==="QUALIFIED_ACTUAL198").map(n=>({module:n.module,source:n.source,object:n.object,qualification:n.qualification,complete_provider_record:P[n.qualification.provider_index]}));
 N.QUALIFICATION.pending_imports=N.CLOSURE.reviewed_pending_parents;
 N.CONTRACTS.current_authority=authority;
 for(const owner of N.CONTRACTS.whole_sources){const n=nm.get(owner.module);owner.source=n.source;owner.full_source_utf8=n.full_source_utf8;if("current_qualification" in owner)owner.current_qualification=n.qualification;}
 for(const r of N.CONTRACTS.contracts){
  const n=nm.get(r.module);
  if(!H.equal(n.source,r.source)){const d=H.contractDeclarations(n.full_source_utf8).find(d=>d.name===r.name);if(!d||d.private||d.full_header!==r.full_header)throw Error("public header mismatch "+r.qualified_name);r.full_declaration=d.full_declaration;r.source_start_utf16=d.source_start_utf16;r.source_end_utf16=d.source_end_utf16;r.source_start_byte=H.textPin(n.full_source_utf8.slice(0,d.source_start_utf16)).bytes;r.source_end_byte=H.textPin(n.full_source_utf8.slice(0,d.source_end_utf16)).bytes;r.header_identity=H.textPin(r.full_header);r.declaration_identity=H.textPin(r.full_declaration);r.source=n.source;}
  r.current_qualification=n.qualification;
 }
 const cpin=H.textPin(JSON.stringify(N.CONTRACTS,null,2)+"\n");
 for(const r of N.REUSE.literal_private_adapters??[]){const n=nm.get(r.donor_module??r.module);if(!n)throw Error("donor missing "+r.name);const d=H.contractDeclarations(n.full_source_utf8).find(d=>d.name===r.name);if(!d||d.full_declaration!==r.full_declaration||d.full_header!==r.full_header)throw Error("literal donor changed "+r.name);if("donor_source" in r)r.donor_source=n.source;if("source" in r)r.source=n.source;if("donor_qualification" in r)r.donor_qualification=n.qualification;if("current_donor_qualification" in r)r.current_donor_qualification=n.qualification;}
 for(const r of N.REUSE.direct_public_uses??[]){const c=N.CONTRACTS.contracts.find(c=>c.qualified_name===r.qualified_name);if(!c)throw Error("direct contract missing "+r.qualified_name);r.source=c.source;r.full_header=c.full_header;if("full_declaration" in r)r.full_declaration=c.full_declaration;if("declaration_identity" in r)r.declaration_identity=c.declaration_identity;if(r.contract)r.contract.document=cpin;const n=nm.get(c.module);if("status" in r)r.status=n.status;}
 N.WORK.current_authority=authority;N.WORK.current_parent_bindings=N.CLOSURE.reviewed_pending_parents;
 return N;
}