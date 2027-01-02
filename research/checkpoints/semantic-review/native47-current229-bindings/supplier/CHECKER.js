
function buildNative47SupplierBinding(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...H.maskLean(s).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const providers=JSON.parse(I.authority.PROVIDERS.raw).providers;
 const providerMap=Object.fromEntries(providers.map((r,i)=>[r.module,{row:r,index:i}]));
 const selected=Object.fromEntries(I.subjects.map(s=>[s.module,s]));
 const authority=Object.fromEntries(Object.entries(I.authority).map(([k,w])=>[k.toLowerCase(),w.pin]));
 const pool=Object.fromEntries(I.owner_sources.map(w=>[w.pin.git_blob,w]));
 function resolve(m){
  if(selected[m]){const s=selected[m];return{module:m,status:"SELECTED_FRESH_NATIVE47_PENDING",selected_index:s.index,source:s.source.pin,driver:s.driver.pin,API:s.API.pin,closure:s.closure.pin,peer:s.peer.pin,full_source_utf8:s.source.raw,imports:imports(s.source.raw)};}
  const p=providerMap[m];if(!p)throw Error("unresolved module "+m);
  const w=pool[p.row.source.git_blob];if(!w)throw Error("missing exact current source "+m);
  return{module:m,status:"QUALIFIED_ACTUAL229",provider_index:p.index,source:p.row.source,object:p.row.object,provider_row:clone(p.row),full_source_utf8:w.raw,imports:imports(w.raw)};
 }
 const effective=new Map(),edges=[],standard=[];
 function visit(m){if(effective.has(m))return;const n=resolve(m);effective.set(m,n);for(const d of n.imports)if(d.startsWith("P196.")){visit(d);edges.push({from:m,to:d,kind:"PROJECT_IMPORT",source:resolve(d).source});}else standard.push({from:m,to:d,kind:"STANDARD_LIBRARY_IMPORT"});}
 for(const s of I.subjects)visit(s.module);
 function cone(m){const result=[],seen=new Set();function go(n){if(seen.has(n))return;seen.add(n);for(const d of resolve(n).imports)if(d.startsWith("P196."))go(d);result.push(n);}go(m);return result;}
 function pathTo(o,value){const out=[];function go(x,p){if(x===value){out.push(p);return;}if(x&&typeof x==="object")for(const[k,v]of Object.entries(x))go(v,p.concat(Array.isArray(x)?Number(k):k));}go(o,[]);if(!out.length)throw Error("exact API text path missing");return out;}
 const contractBindings=[],rebound=[];
 const targets=I.subjects.map(s=>{
   const A=JSON.parse(s.API.raw),P=JSON.parse(s.peer.raw),imps=imports(s.source.raw),rawAudits=audits(s.source.raw),ordered=audits(s.driver.raw);
   const types=A.public_types,cs=A.used_defining_contracts?.complete_contracts||A.used_defining_contracts?.contracts||A.direct_defining_contracts;
   if(!Array.isArray(cs))throw Error("missing contracts "+s.module);
   for(const r of cs){
    const owner=resolve(r.module||r.owner_module);let d=r;
    if(!H.equal(r.source,owner.source)){
      const ds=H.contractDeclarations(owner.full_source_utf8).filter(x=>x.name===r.name);
      if(ds.length!==1)throw Error("ambiguous changed owner "+r.qualified_name);d=ds[0];
    }
    const i=d.full_declaration.indexOf(" := by"),fh=/\btheorem\b/.test(d.full_header)&&i>=0?d.full_declaration.slice(0,i):d.full_header;
    if(fh!==r.full_header)throw Error("public contract changed "+s.module+" "+r.qualified_name);
    const current={...clone(r),source:owner.source,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_end_utf16,source_start_byte:H.utf8(owner.full_source_utf8.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(owner.full_source_utf8.slice(0,d.source_end_utf16)).length,full_header:fh,full_declaration:d.full_declaration,header_identity:H.textPin(fh),declaration_identity:H.textPin(d.full_declaration)};
    const currentOwner=owner.status==="QUALIFIED_ACTUAL229"?{module:owner.module,status:owner.status,provider_index:owner.provider_index,source:owner.source,object:owner.object}:{module:owner.module,status:owner.status,selected_index:owner.selected_index,source:owner.source,driver:owner.driver,API:owner.API,peer:owner.peer};
    const row={consumer_index:s.index,consumer_module:s.module,retained_consumer_API:s.API.pin,contract_index:r.index,qualified_name:r.qualified_name||r.name,historical_contract:clone(r),current_contract:current,current_owner:currentOwner,header_literal:true,body_literal:r.full_declaration===d.full_declaration,source_rebound:!H.equal(r.source,owner.source)};
    contractBindings.push(row);if(row.source_rebound)rebound.push(row);
   }
   const auditPaths=[];for(const k of ["ordered_axiom_audits","ordered_source_axiom_audits","ordered_type_axiom_audits"])if(H.equal(A[k],ordered))auditPaths.push([k]);if(!auditPaths.length)throw Error("ordered audit path "+s.module);
   return{index:s.index,module:s.module,source:s.source.pin,driver:s.driver.pin,API:s.API.pin,closure:s.closure.pin,peer:s.peer.pin,peer_status:P.status,peer_identity_layout:"SUBJECT",peer_findings_check:{path:["findings"],expected:[]},source_text_paths:pathTo(A,s.source.raw),driver_text_paths:pathTo(A,s.driver.raw),ordered_audit_paths:auditPaths,imports:imps,raw_source_audits:rawAudits,ordered_audits:ordered,public_type_count:types.length,complete_public_types:clone(types),direct_dependencies:imps.filter(m=>m.startsWith("P196.")).map(m=>{const n=resolve(m);return n.status==="QUALIFIED_ACTUAL229"?{module:m,status:n.status,provider_index:n.provider_index,source:n.source,object:n.object}:{module:m,status:n.status,selected_index:n.selected_index,source:n.source,driver:n.driver,API:n.API,peer:n.peer};}),effective_closure_modules:cone(s.module),frozen_API_retained:true,source_and_driver_retained:true,source_freshness:"NOT_IN_ACTUAL229_PROVIDER_SOURCES_OR_CURRENT1183_EXCLUSIONS",native_status:"UNINVOKED"};
 });
 const nodes=[...effective.values()],qualified=nodes.filter(n=>n.status==="QUALIFIED_ACTUAL229");
 const parentBindings={schema:"NATIVE47_REPAIRED_PARENT_INTERFACE_BINDINGS_V1",authority,subjects:targets.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.driver,API:t.API,peer:t.peer})),contracts:contractBindings,rebound_contracts:rebound,counts:{contracts:contractBindings.length,rebound_contracts:rebound.length,headers_literal:contractBindings.filter(r=>r.header_literal).length,whole_bodies_literal:contractBindings.filter(r=>r.body_literal).length,reviewed_changed_bodies:contractBindings.filter(r=>!r.body_literal).length},repair_lineage:I.repair_lineage,scope:"Frozen source/driver/API bytes are retained. Exact current declaration extents and full bodies join repaired owners. The two changed imported theorem proof bodies are the separately reviewed Native46 source repairs; their complete public headers remain literal.",source_changes:0,driver_changes:0,API_changes:0,native_invocations:0};
 const qualification={schema:"NATIVE47_ACTUAL229_TEN_SUBJECT_SUPPLIER_QUALIFICATION_V1",status:"COMPLETE_CURRENT_AUTHORITY_AND_SELECTED_PARENT_BINDING_PENDING_NATIVE",authority,retained_actual225:JSON.parse(I.authority.RATIFICATION.raw).prior_authority,root_selection:I.root_selection.pin,retained_seed:I.seed.pin,exact_current_target_selectors:I.exact_selectors.pin,targets,qualified_suppliers:qualified,selected_pending_suppliers:nodes.filter(n=>n.status==="SELECTED_FRESH_NATIVE47_PENDING").map(({full_source_utf8,...r})=>r),project_edges:edges,standard_edges:standard,unchanged_uninvoked_bindings:I.uninvoked_binding.pin,counts:{provider_authority:229,source_exclusions:1183,sources:targets.length,source_bytes:targets.reduce((a,t)=>a+t.source.bytes,0),driver_bytes:targets.reduce((a,t)=>a+t.driver.bytes,0),full_public_types:targets.reduce((a,t)=>a+t.public_type_count,0),ordered_audits:targets.reduce((a,t)=>a+t.ordered_audits.length,0),effective_modules:nodes.length,qualified_suppliers:qualified.length,selected_pending_suppliers:targets.length,used_contracts:contractBindings.length,rebound_contracts:rebound.length},scope:"Additive actual229 qualification and exact fixed-ten dependency bindings only. Primary source/driver/API bytes and historical authority snapshots remain literal. Actual46 accepted objects remain qualified suppliers without recompilation.",source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,ref_mutations:0,findings:[]};
 const targetBindings={schema:"NATIVE47_EXACT_TEN_TARGET_BINDINGS_V1",authority,root_selection:I.root_selection.pin,retained_seed:I.seed.pin,exact_current_target_selectors:I.exact_selectors.pin,retained_original_manifest46:JSON.parse(I.seed.raw).retained_original_manifest46,targets,counts:qualification.counts,source_changes:0,driver_changes:0,API_changes:0,execution:{compiler:0,native:0,controller:0,observer:0,adopter:0,publisher:0,ref_mutations:0}};

 const family=targets.map(t=>{
  const s=selected[t.module],historical=Object.fromEntries(s.historical_closure_nodes.map(n=>[n.module,n]));
  const q=[],p=[];
  for(const m of t.effective_closure_modules)if(m!==t.module){
   const n=resolve(m),h=historical[m];
   if(n.status==="QUALIFIED_ACTUAL229")q.push({module:m,source:n.source,object:n.object,qualification:{authority:authority.providers,path:["providers",n.provider_index],provider_index:n.provider_index,status:"QUALIFIED_ACTUAL229"},record:n.provider_row,historical_closure_node_index:h?.index??null,historical_node_status:h?.status??null});
   else p.push({module:m,source:n.source,driver:n.driver,API:n.API,primary_API:n.API,peer:n.peer,peer_status:JSON.parse(selected[m].peer.raw).status,closure:n.closure,selected_index:n.selected_index,status:"REVIEWED_PENDING_NATIVE_SAME_SELECTION",historical_closure_node_index:h?.index??null,historical_node_qualification:h?.qualification??null,historical_source:h?.source??null,current_source_resolution:{kind:H.equal(h?.source,n.source)?"LITERAL_SELECTED_SOURCE":"MEASURED_REPAIR_PUBLIC_INTERFACE_RETAINED",source_inverse:I.repair_lineage.find(r=>r.module===m)?.source_inverse||null,current_full_peer:n.peer}});
  }
  return{index:t.index,module:t.module,source:t.source,driver:t.driver,API:t.API,primary_API:t.API,closure:t.closure,peer:t.peer,peer_status:t.peer_status,authority,qualified:q,pending:p,own_status:"SOURCE_ONLY_UNCOMPILED",counts:{qualified:q.length,pending:p.length,own:1,total:q.length+p.length+1},primary_API_and_closure_unchanged:true,full_public_type_count:t.public_type_count,ordered_axiom_audits:t.ordered_audits,source_audit_projection:{raw:t.raw_source_audits,namespace:t.module,qualified:t.ordered_audits}};
 });
 qualification.subjects=family;
 qualification.retained_primary_authority=JSON.parse(I.authority.RATIFICATION.raw).prior_authority;
 qualification.retained_native46_qualification=I.prior_supplier.pin;
 qualification.retained_native46_uninvoked={input:I.uninvoked_binding.pin,subjects:clone(JSON.parse(I.uninvoked_binding.raw).subjects),members:I.uninvoked_members.map(m=>({selected_index:m.selected_index,document:m.document.pin}))};
 qualification.counts={...qualification.counts,subjects:targets.length,public_types:qualification.counts.full_public_types,qualified_references:family.reduce((a,s)=>a+s.qualified.length,0),reviewed_pending_references:family.reduce((a,s)=>a+s.pending.length,0),unique_qualified_modules:qualified.length,own:targets.length,actual_provider_count:229,retained_provider_prefix:225};
 parentBindings.retained_native46_parent_interfaces=I.prior_parent_bindings.pin;
 parentBindings.consumer_contract_bindings=rebound.map(r=>({consumer:r.consumer_module,consumer_API:r.retained_consumer_API,contract_index:r.contract_index,qualified_name:r.qualified_name,historical_contract:r.historical_contract,selected_contract:r.current_contract,source_inverse:I.repair_lineage.find(x=>x.module===r.current_owner.module)?.source_inverse||null,full_source_header_literal:r.header_literal,whole_declaration_literal:r.body_literal,primary_consumer_API_unchanged:true,current_owner:r.current_owner}));
 parentBindings.contract_paths=I.subjects.map(s=>{const A=JSON.parse(s.API.raw);const path=Array.isArray(A.used_defining_contracts?.complete_contracts)?["used_defining_contracts","complete_contracts"]:Array.isArray(A.used_defining_contracts?.contracts)?["used_defining_contracts","contracts"]:["direct_defining_contracts"];return{selected_index:s.index,module:s.module,API:s.API.pin,path};});
 parentBindings.repair_interfaces=I.repair_documents.map(w=>{
  const v=JSON.parse(w.raw),before=H.contractDeclarations(v.full_before_utf8),after=H.contractDeclarations(v.full_after_utf8);
  const fh=d=>{const k=d.full_declaration.indexOf(" := by");return /\btheorem\b/.test(d.full_header)&&k>=0?d.full_declaration.slice(0,k):d.full_header;};
  const rows=after.map(d=>{const b=before.find(x=>x.name===d.name);return{name:d.name,before:{...b,full_header:fh(b)},after:{...d,full_header:fh(d)},full_header_literal:fh(b)===fh(d),whole_declaration_literal:b.full_declaration===d.full_declaration};});
  const line=I.repair_lineage.find(r=>H.equal(r.source,v.after));
  return{key:line.module.split(".").pop(),module:line.module,before:v.before,after:v.after,driver:line.driver,source_inverse:w.pin,current_API:line.API,current_full_peer:line.full_peer,all_headers_literal:rows.every(r=>r.full_header_literal),non_theorem_definitions_literal:rows.filter(r=>!/\btheorem\b/.test(r.before.full_header)).every(r=>r.whole_declaration_literal),rows};
 });
 qualification.repaired_parent_interfaces=H.textPin(JSON.stringify(parentBindings,null,2)+"\n");
 targetBindings.counts=qualification.counts;
 return{qualification,parentBindings,targetBindings};
}

function checkCurrent229SupplierInventory(I,H){
 const checks=[],findings=[];
 function ok(label,value){const pass=!!value;checks.push({label,ok:pass});if(!pass)findings.push(label);}
 function eq(label,a,b){ok(label,H.equal(a,b));}
 function whole(label,w){eq(label+".whole_identity",H.textPin(w.raw),w.pin);}
 function at(o,path){for(const k of path)o=o[k];return o;}
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...H.maskLean(s).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const out=buildNative47SupplierBinding(I,H),Q=out.qualification,B=out.parentBindings,T=out.targetBindings;
 for(const[k,w]of Object.entries(I.authority))whole("authority."+k,w);
 for(const[k,w]of Object.entries(I.prior225))whole("prior225."+k,w);
 for(const k of ["root_selection","seed","exact_selectors","uninvoked_binding","original46_inventory"])whole(k,I[k]);
 const ps=JSON.parse(I.authority.PROVIDERS.raw),old=JSON.parse(I.prior225.PROVIDERS.raw),cur=JSON.parse(I.authority.CURRENT.raw),oldcur=JSON.parse(I.prior225.CURRENT.raw),rat=JSON.parse(I.authority.RATIFICATION.raw),ad=JSON.parse(I.authority.ADOPTION.raw),root=JSON.parse(I.root_selection.raw),X=JSON.parse(I.exact_selectors.raw);
 eq("actual.provider_pin",I.authority.PROVIDERS.pin.git_blob,"0b99aa8938764102139babadc86a83e8d47f1d25");
 eq("actual.current_pin",I.authority.CURRENT.pin.git_blob,"6a6d4b26f9659c4acc79934e76c7e6cf5e9c8dc3");
 eq("actual.adoption_pin",I.authority.ADOPTION.pin.git_blob,"4aec04f2e9c607beca21cac41cf524f8c5f286fc");
 eq("actual.ratification_pin",I.authority.RATIFICATION.pin.git_blob,"29a17c17cf1a374cf330a052703835ef4751cb78");
 eq("actual.providers_count",ps.providers.length,229);eq("actual.first225_literal",ps.providers.slice(0,225),old.providers);
 eq("actual.exclusions",cur.count,1183);eq("actual.exclusions_length",cur.excluded_source_ids.length,1183);
 eq("actual.exclusion_sorted_union",cur.excluded_source_ids,[...new Set([...oldcur.excluded_source_ids,...cur.entered_native46.map(r=>r.source.git_blob)])].sort());
 eq("actual.exclusion_ordering",cur.ordering,"SORTED_UNION_PRIOR1177_AND_EXACT_NATIVE46_SOURCE_CONSUMED_MARKERS");
 eq("actual.provider_objects",ps.providers.reduce((a,p)=>a+p.object.bytes,0),132088400);
 for(const k of ["providers","current","adoption"])eq("ratification."+k,rat[k],Q.authority[k]);
 eq("ratification.first225",rat.first225_complete_rows_literal,true);
 eq("ratification.admitted",rat.admitted_modules.length,4);eq("ratification.new_types",rat.counts.new_public_types,21);
 eq("selection.exact_pin",Q.exact_current_target_selectors,I.exact_selectors.pin);
 eq("selection.source_count",I.subjects.length,10);eq("selection.targets_count",X.build_order.length,10);
 eq("selection.source_bytes",Q.counts.source_bytes,59115);eq("selection.driver_bytes",Q.counts.driver_bytes,15167);eq("selection.types",Q.counts.full_public_types,24);eq("selection.audits",Q.counts.ordered_audits,24);
 const subjectBy=Object.fromEntries(I.subjects.map(s=>[s.module,s]));
 const providerBy=Object.fromEntries(ps.providers.map((p,i)=>[p.module,{row:p,index:i}]));
 const sourceBy=Object.fromEntries(I.owner_sources.map(w=>[w.module,w]));
 const observedDecls={};
 for(const w of I.owner_sources){whole("owner."+w.module,w);observedDecls[w.module]=H.contractDeclarations(w.raw);}
 const nodeBy=Object.fromEntries([...Q.qualified_suppliers,...Q.selected_pending_suppliers].map(n=>[n.module,n]));
 eq("closure.modules",Object.keys(nodeBy).length,61);eq("closure.qualified",Q.qualified_suppliers.length,51);
 for(const n of Q.qualified_suppliers){
   const p=ps.providers[n.provider_index];eq("qualified.row."+n.module,n.provider_row,p);eq("qualified.source."+n.module,n.source,p.source);eq("qualified.object."+n.module,n.object,p.object);
   eq("qualified.source_identity."+n.module,H.textPin(n.full_source_utf8),n.source);eq("qualified.imports."+n.module,n.imports,imports(n.full_source_utf8));
 }
 const expectedEdges=[],expectedStd=[];
 for(const n of [...Q.qualified_suppliers,...Q.selected_pending_suppliers])for(const m of n.imports)if(m.startsWith("P196.")){ok("closed.import."+n.module+"."+m,!!nodeBy[m]);expectedEdges.push(n.module+"->"+m);}else expectedStd.push(n.module+"->"+m);
 eq("closure.project_edges",Q.project_edges.map(e=>e.from+"->"+e.to).sort(),expectedEdges.sort());
 eq("closure.standard_edges",Q.standard_edges.map(e=>e.from+"->"+e.to).sort(),expectedStd.sort());
 for(const s of I.subjects){
   const i=s.index,A=JSON.parse(s.API.raw),P=JSON.parse(s.peer.raw),t=T.targets[i],r=X.build_order[i],f=Q.subjects[i];
   for(const k of ["source","driver","API","peer"])whole("subject."+i+"."+k,s[k]);
   eq("root.module."+i,root.targets[i].module,s.module);eq("root.source."+i,root.targets[i].source_git_blob,s.source.pin.git_blob);eq("root.driver."+i,root.targets[i].driver_git_blob,s.driver.pin.git_blob);
   eq("selected.source."+i,r.source,s.source.pin);eq("selected.driver."+i,r.public_type_audit.source,s.driver.pin);eq("selected.API."+i,r.api,s.API.pin);eq("selected.peer."+i,r.peer,s.peer.pin);
   eq("selected.namespace."+i,r.namespace,s.module);eq("selected.imports."+i,r.imports,imports(s.source.raw));
   eq("selected.source_text."+i,at(A,r.api_source_text_path),s.source.raw);eq("selected.driver_text."+i,at(A,r.api_driver_text_path),s.driver.raw);
   eq("selected.audit_path."+i,at(A,r.api_ordered_audits_path),r.audits);
   eq("peer.subject_source."+i,P.subject.source,s.source.pin);eq("peer.subject_driver."+i,P.subject.driver,s.driver.pin);eq("peer.subject_API."+i,P.subject.API,s.API.pin);
   eq("peer.status."+i,P.status,r.peer_status);eq("peer.findings."+i,P.findings,[]);eq("peer.standard_shape."+i,r.peer_identity_layout,"SUBJECT");
   ok("peer.closed_pending."+i,/CLOSED/.test(P.status)&&/PENDING_NATIVE/.test(P.status));
   eq("API.subject_source."+i,A.subject.source,s.source.pin);eq("API.subject_driver."+i,A.subject.driver,s.driver.pin);
   eq("types.complete_rows."+i,t.complete_public_types,A.public_types);eq("types.count."+i,A.public_types.length,r.public_type_audit.public_type_count);
   eq("audits.driver."+i,audits(s.driver.raw),r.audits);
   eq("audits.source_projection."+i,audits(s.source.raw).map(n=>n.includes(".")?n:s.module+"."+n),r.audits);
   ok("fresh.not_consumed."+i,!cur.excluded_source_ids.includes(s.source.pin.git_blob));ok("fresh.not_qualified."+i,!ps.providers.some(p=>H.equal(p.source,s.source.pin)));
   eq("closure.frozen_pin."+i,f.closure,s.closure.pin);eq("API.frozen_pin."+i,f.primary_API,s.API.pin);
   eq("closure.subject_members."+i,[...f.qualified.map(q=>q.module),...f.pending.map(p=>p.module),s.module].sort(),[...t.effective_closure_modules].sort());
   eq("closure.subject_count."+i,f.counts.total,t.effective_closure_modules.length);
   const freshDirect=t.direct_dependencies.filter(d=>d.status==="SELECTED_FRESH_NATIVE47_PENDING").map(d=>d.selected_index).sort((a,b)=>a-b);
   eq("closure.direct_selected."+i,freshDirect,[...root.targets[i].proposed_fresh_dependencies].sort((a,b)=>a-b));
   for(const q of f.qualified){
     eq("qualified.subject_row."+i+"."+q.module,q.record,ps.providers[q.qualification.provider_index]);
     eq("qualified.subject_authority."+i+"."+q.module,q.qualification.authority,I.authority.PROVIDERS.pin);
     eq("qualified.subject_source."+i+"."+q.module,q.source,q.record.source);
     eq("qualified.subject_object."+i+"."+q.module,q.object,q.record.object);
   }
   for(const p of f.pending){
     const owner=I.subjects[p.selected_index];ok("pending.order."+i+"."+p.module,p.selected_index<i);
     eq("pending.source."+i+"."+p.module,p.source,owner.source.pin);eq("pending.API."+i+"."+p.module,p.API,owner.API.pin);eq("pending.peer."+i+"."+p.module,p.peer,owner.peer.pin);
   }
 }
 eq("contracts.count",B.contracts.length,171);eq("contracts.rebound",B.rebound_contracts.length,8);
 eq("contracts.literal_headers",B.counts.headers_literal,171);eq("contracts.changed_bodies",B.counts.reviewed_changed_bodies,2);
 const changedNames=B.contracts.filter(r=>!r.body_literal).map(r=>r.qualified_name).sort();
 eq("contracts.exact_changed_bodies",changedNames,["P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_return","P196.OriginalMotifScalarCoreBoundary.scalar_core_edge_legal"].sort());
 eq("contracts.paths",B.contract_paths.length,10);
 for(const r of B.contracts){
   const tag=r.consumer_index+"."+r.contract_index,A=JSON.parse(I.subjects[r.consumer_index].API.raw),loc=B.contract_paths[r.consumer_index],historical=at(A,loc.path)[r.contract_index],o=sourceBy[r.current_owner.module],c=r.current_contract;
   eq("contract.historical."+tag,r.historical_contract,historical);
   eq("contract.header_literal."+tag,c.full_header,historical.full_header);
   eq("contract.source."+tag,c.source,o.pin);eq("contract.full_slice."+tag,o.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
   eq("contract.extent_bytes."+tag,[c.source_start_byte,c.source_end_byte],[H.utf8(o.raw.slice(0,c.source_start_utf16)).length,H.utf8(o.raw.slice(0,c.source_end_utf16)).length]);
   eq("contract.header_identity."+tag,H.textPin(c.full_header),c.header_identity);eq("contract.body_identity."+tag,H.textPin(c.full_declaration),c.declaration_identity);
   eq("contract.body_flag."+tag,r.body_literal,c.full_declaration===historical.full_declaration);
   if(r.current_owner.status==="QUALIFIED_ACTUAL229"){const p=ps.providers[r.current_owner.provider_index];eq("contract.qualified_owner."+tag,r.current_owner.source,p.source);}
   else{const s=I.subjects[r.current_owner.selected_index];eq("contract.selected_owner."+tag,r.current_owner.source,s.source.pin);eq("contract.selected_peer."+tag,r.current_owner.peer,s.peer.pin);}
 }
 for(const w of I.repair_documents){
   whole("repair.inverse."+w.pin.git_blob,w);
   const v=JSON.parse(w.raw),line=I.repair_lineage.find(r=>H.equal(r.source,v.after));
   ok("repair.selected_source",!!line);eq("repair.full_before_identity."+line.module,H.textPin(v.full_before_utf8),v.before);eq("repair.full_after_identity."+line.module,H.textPin(v.full_after_utf8),v.after);
   eq("repair.two_regions."+line.module,v.regions.length,2);
   const it=B.repair_interfaces.find(r=>r.module===line.module);eq("repair.headers_literal."+line.module,it.all_headers_literal,true);eq("repair.definitions_literal."+line.module,it.non_theorem_definitions_literal,true);
   const pubBefore=H.contractDeclarations(v.full_before_utf8).filter(d=>!d.private).map(d=>d.name),pubAfter=H.contractDeclarations(v.full_after_utf8).filter(d=>!d.private).map(d=>d.name);
   eq("repair.public_names."+line.module,pubBefore,pubAfter);
 }
 const U=JSON.parse(I.uninvoked_binding.raw),inv=JSON.parse(I.original46_inventory.raw);
 eq("uninvoked.count",U.subjects.length,3);
 eq("uninvoked.selected_indexes",U.subjects.map(r=>r.selected_index),[1,2,4]);
 eq("uninvoked.original_indexes",U.subjects.map(r=>r.prior_native46_index),[4,5,8]);
 for(const r of U.subjects){
   const s=I.subjects[r.selected_index],w=I.uninvoked_members.find(m=>m.selected_index===r.selected_index).document,d=JSON.parse(w.raw);
   whole("uninvoked.member."+r.selected_index,w);eq("uninvoked.source."+r.selected_index,d.source,s.source.pin);eq("uninvoked.module."+r.selected_index,d.module,s.module);
   eq("uninvoked.status."+r.selected_index,d.status,"EXPLICIT_UNINVOKED");eq("uninvoked.zero_compiler."+r.selected_index,d.compiler_invocations,0);
   eq("uninvoked.current_row."+r.selected_index,cur.native46_uninvoked.find(x=>x.index===r.prior_native46_index),r.complete_disposition);
   eq("uninvoked.inventory."+r.selected_index,inv.files.find(x=>x.path===r.original_uninvoked.path)?.pin,w.pin);
 }
 eq("qualification.parent_packet",Q.repaired_parent_interfaces,H.textPin(JSON.stringify(B,null,2)+"\n"));
 eq("counts.qualified_refs",Q.counts.qualified_references,Q.subjects.reduce((a,s)=>a+s.qualified.length,0));
 eq("counts.pending_refs",Q.counts.reviewed_pending_references,Q.subjects.reduce((a,s)=>a+s.pending.length,0));
 return{schema:"NATIVE47_ACTUAL229_SUPPLIER_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",qualification_base:H.textPin(JSON.stringify(Q,null,2)+"\n"),parent_bindings:H.textPin(JSON.stringify(B,null,2)+"\n"),target_bindings:H.textPin(JSON.stringify(T,null,2)+"\n"),comparisons:checks.length,checks,findings,counts:Q.counts,source_invocations:0,type_invocations:0,native_invocations:0,scope:"Pure exact current229 supplier, source/API/peer, full declaration-interface and fixed target binding checks. No mathematical proof is rerun and no actual source/controller/observer/adopter is invoked."};
}
