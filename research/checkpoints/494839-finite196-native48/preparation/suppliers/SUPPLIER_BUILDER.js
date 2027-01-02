
function buildNative48SupplierBinding(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...H.maskLean(s).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const providers=JSON.parse(I.authority.PROVIDERS.raw).providers;
 const providerMap=Object.fromEntries(providers.map((r,i)=>[r.module,{row:r,index:i}]));
 const selected=Object.fromEntries(I.subjects.map(s=>[s.module,s]));
 const authority=Object.fromEntries(Object.entries(I.authority).map(([k,w])=>[k.toLowerCase(),w.pin]));
 const pool=Object.fromEntries(I.owner_sources.map(w=>[w.pin.git_blob,w]));
 function resolve(m){
  if(selected[m]){const s=selected[m];return{module:m,status:"SELECTED_FRESH_NATIVE48_PENDING",selected_index:s.index,source:s.source.pin,driver:s.driver.pin,API:s.API.pin,closure:s.closure.pin,peer:s.peer.pin,full_source_utf8:s.source.raw,imports:imports(s.source.raw)};}
  const p=providerMap[m];if(!p)throw Error("unresolved module "+m);
  const w=pool[p.row.source.git_blob];if(!w)throw Error("missing exact current source "+m);
  return{module:m,status:"QUALIFIED_ACTUAL233",provider_index:p.index,source:p.row.source,object:p.row.object,provider_row:clone(p.row),full_source_utf8:w.raw,imports:imports(w.raw)};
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
   for(const [contractIndex,r] of cs.entries()){
    const owner=resolve(r.module||r.owner_module);let d=r;
    if(!H.equal(r.source,owner.source)){
      const ds=H.contractDeclarations(owner.full_source_utf8).filter(x=>x.name===r.name);
      if(ds.length!==1)throw Error("ambiguous changed owner "+r.qualified_name);d=ds[0];
    }
    const i=d.full_declaration.indexOf(" := by"),fh=/\btheorem\b/.test(d.full_header)&&i>=0?d.full_declaration.slice(0,i):d.full_header;
    if(fh!==r.full_header)throw Error("public contract changed "+s.module+" "+r.qualified_name);
    const current={...clone(r),source:owner.source,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_end_utf16,source_start_byte:H.utf8(owner.full_source_utf8.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(owner.full_source_utf8.slice(0,d.source_end_utf16)).length,full_header:fh,full_declaration:d.full_declaration,header_identity:H.textPin(fh),declaration_identity:H.textPin(d.full_declaration)};
    const currentOwner=owner.status==="QUALIFIED_ACTUAL233"?{module:owner.module,status:owner.status,provider_index:owner.provider_index,source:owner.source,object:owner.object}:{module:owner.module,status:owner.status,selected_index:owner.selected_index,source:owner.source,driver:owner.driver,API:owner.API,peer:owner.peer};
    const row={consumer_index:s.index,consumer_module:s.module,retained_consumer_API:s.API.pin,contract_index:contractIndex,qualified_name:r.qualified_name||r.name,historical_contract:clone(r),current_contract:current,current_owner:currentOwner,header_literal:true,body_literal:r.full_declaration===d.full_declaration,source_rebound:!H.equal(r.source,owner.source)};
    contractBindings.push(row);if(row.source_rebound)rebound.push(row);
   }
   const auditPaths=[];for(const k of ["ordered_axiom_audits","ordered_source_axiom_audits","ordered_type_axiom_audits"])if(H.equal(A[k],ordered))auditPaths.push([k]);if(!auditPaths.length)throw Error("ordered audit path "+s.module);
   return{index:s.index,module:s.module,source:s.source.pin,driver:s.driver.pin,API:s.API.pin,closure:s.closure.pin,peer:s.peer.pin,peer_status:P.status,peer_identity_layout:"SUBJECT",peer_findings_check:{path:["findings"],expected:[]},source_text_paths:pathTo(A,s.source.raw),driver_text_paths:pathTo(A,s.driver.raw),ordered_audit_paths:auditPaths,imports:imps,raw_source_audits:rawAudits,ordered_audits:ordered,public_type_count:types.length,complete_public_types:clone(types),direct_dependencies:imps.filter(m=>m.startsWith("P196.")).map(m=>{const n=resolve(m);return n.status==="QUALIFIED_ACTUAL233"?{module:m,status:n.status,provider_index:n.provider_index,source:n.source,object:n.object}:{module:m,status:n.status,selected_index:n.selected_index,source:n.source,driver:n.driver,API:n.API,peer:n.peer};}),effective_closure_modules:cone(s.module),frozen_API_retained:true,source_and_driver_retained:true,source_freshness:"NOT_IN_ACTUAL233_PROVIDER_SOURCES_OR_CURRENT1189_EXCLUSIONS",native_status:"UNINVOKED"};
 });
 const nodes=[...effective.values()],qualified=nodes.filter(n=>n.status==="QUALIFIED_ACTUAL233");
 const parentBindings={schema:"NATIVE48_REPAIRED_PARENT_INTERFACE_BINDINGS_V1",authority,subjects:targets.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.driver,API:t.API,peer:t.peer})),contracts:contractBindings,rebound_contracts:rebound,counts:{contracts:contractBindings.length,rebound_contracts:rebound.length,headers_literal:contractBindings.filter(r=>r.header_literal).length,whole_bodies_literal:contractBindings.filter(r=>r.body_literal).length,reviewed_changed_bodies:contractBindings.filter(r=>!r.body_literal).length},repair_lineage:I.repair_lineage,scope:"Frozen source/driver/API bytes are retained. Exact current declaration extents and full bodies join repaired owners. Current used headers remain literal. Historical admitted proof repairs are retained through the closed prior effective bindings. The current measured ReturnedBoundary public proof and ReturnBudget private middle_ge repair remain explicitly distinct.",source_changes:0,driver_changes:0,API_changes:0,native_invocations:0};
 const qualification={schema:"NATIVE48_ACTUAL233_NINE_SUBJECT_SUPPLIER_QUALIFICATION_V1",status:"COMPLETE_CURRENT_AUTHORITY_AND_SELECTED_PARENT_BINDING_PENDING_NATIVE",authority,retained_actual229:JSON.parse(I.authority.RATIFICATION.raw).prior_authority,root_selection:I.root_selection.pin,retained_seed:I.seed.pin,exact_current_target_selectors:I.exact_selectors.pin,targets,qualified_suppliers:qualified,selected_pending_suppliers:nodes.filter(n=>n.status==="SELECTED_FRESH_NATIVE48_PENDING").map(({full_source_utf8,...r})=>r),project_edges:edges,standard_edges:standard,unchanged_uninvoked_bindings:I.uninvoked_binding.pin,counts:{provider_authority:233,source_exclusions:1189,sources:targets.length,source_bytes:targets.reduce((a,t)=>a+t.source.bytes,0),driver_bytes:targets.reduce((a,t)=>a+t.driver.bytes,0),full_public_types:targets.reduce((a,t)=>a+t.public_type_count,0),ordered_audits:targets.reduce((a,t)=>a+t.ordered_audits.length,0),effective_modules:nodes.length,qualified_suppliers:qualified.length,selected_pending_suppliers:targets.length,used_contracts:contractBindings.length,rebound_contracts:rebound.length},scope:"Additive actual233 qualification and exact fixed-nine dependency bindings only. Primary source/driver/API bytes and historical authority snapshots remain literal. Actual47 accepted objects remain qualified suppliers without recompilation.",source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,ref_mutations:0,findings:[]};
 const targetBindings={schema:"NATIVE48_EXACT_NINE_TARGET_BINDINGS_V1",authority,root_selection:I.root_selection.pin,retained_seed:I.seed.pin,exact_current_target_selectors:I.exact_selectors.pin,retained_original_manifest47:I.original_manifest47.pin,targets,counts:qualification.counts,source_changes:0,driver_changes:0,API_changes:0,execution:{compiler:0,native:0,controller:0,observer:0,adopter:0,publisher:0,ref_mutations:0}};

 const family=targets.map(t=>{
  const s=selected[t.module],historical=Object.fromEntries(s.historical_closure_nodes.map(n=>[n.module,n]));
  const q=[],p=[];
  for(const m of t.effective_closure_modules)if(m!==t.module){
   const n=resolve(m),h=historical[m];
   if(n.status==="QUALIFIED_ACTUAL233")q.push({module:m,source:n.source,object:n.object,qualification:{authority:authority.providers,path:["providers",n.provider_index],provider_index:n.provider_index,status:"QUALIFIED_ACTUAL233"},record:n.provider_row,historical_closure_node_index:h?.index??null,historical_node_status:h?.status??null});
   else p.push({module:m,source:n.source,driver:n.driver,API:n.API,primary_API:n.API,peer:n.peer,peer_status:JSON.parse(selected[m].peer.raw).status,closure:n.closure,selected_index:n.selected_index,status:"REVIEWED_PENDING_NATIVE_SAME_SELECTION",historical_closure_node_index:h?.index??null,historical_node_qualification:h?.qualification??null,historical_source:h?.source??null,current_source_resolution:{kind:H.equal(h?.source,n.source)?"LITERAL_SELECTED_SOURCE":"MEASURED_REPAIR_PUBLIC_INTERFACE_RETAINED",source_inverse:I.repair_lineage.find(r=>r.module===m)?.source_inverse||null,current_full_peer:n.peer}});
  }
  return{index:t.index,module:t.module,source:t.source,driver:t.driver,API:t.API,primary_API:t.API,closure:t.closure,peer:t.peer,peer_status:t.peer_status,authority,qualified:q,pending:p,own_status:"SOURCE_ONLY_UNCOMPILED",counts:{qualified:q.length,pending:p.length,own:1,total:q.length+p.length+1},primary_API_and_closure_unchanged:true,full_public_type_count:t.public_type_count,ordered_axiom_audits:t.ordered_audits,source_audit_projection:{raw:t.raw_source_audits,namespace:t.module,qualified:t.ordered_audits}};
 });
 qualification.subjects=family;
 qualification.retained_primary_authority=JSON.parse(I.authority.RATIFICATION.raw).prior_authority;
 qualification.retained_native47_qualification=I.prior_supplier.pin;
 qualification.retained_native47_uninvoked={input:I.uninvoked_binding.pin,subjects:clone(JSON.parse(I.uninvoked_binding.raw).subjects),members:I.uninvoked_members.map(m=>({selected_index:m.selected_index,document:m.document.pin}))};
 qualification.counts={...qualification.counts,subjects:targets.length,public_types:qualification.counts.full_public_types,qualified_references:family.reduce((a,s)=>a+s.qualified.length,0),reviewed_pending_references:family.reduce((a,s)=>a+s.pending.length,0),unique_qualified_modules:qualified.length,own:targets.length,actual_provider_count:233,retained_provider_prefix:229};
 parentBindings.retained_native47_parent_interfaces=I.prior_parent_bindings.pin;
 parentBindings.consumer_contract_bindings=rebound.map(r=>({consumer:r.consumer_module,consumer_API:r.retained_consumer_API,contract_index:r.contract_index,qualified_name:r.qualified_name,historical_contract:r.historical_contract,selected_contract:r.current_contract,source_inverse:I.repair_lineage.find(x=>x.module===r.current_owner.module)?.source_inverse||null,full_source_header_literal:r.header_literal,whole_declaration_literal:r.body_literal,primary_consumer_API_unchanged:true,current_owner:r.current_owner}));
 parentBindings.contract_paths=I.subjects.map(s=>{const A=JSON.parse(s.API.raw);const path=Array.isArray(A.used_defining_contracts?.complete_contracts)?["used_defining_contracts","complete_contracts"]:Array.isArray(A.used_defining_contracts?.contracts)?["used_defining_contracts","contracts"]:["direct_defining_contracts"];return{selected_index:s.index,module:s.module,API:s.API.pin,path};});
 parentBindings.repair_interfaces=I.repair_documents.map(w=>{
  const v=JSON.parse(w.raw),before=H.contractDeclarations(v.full_before_utf8),after=H.contractDeclarations(v.full_after_utf8);
  const fh=d=>{const k=d.full_declaration.indexOf(" := by");return /\btheorem\b/.test(d.full_header)&&k>=0?d.full_declaration.slice(0,k):d.full_header;};
  const rows=after.map(d=>{const b=before.find(x=>x.name===d.name);return{name:d.name,before:{...b,full_header:fh(b)},after:{...d,full_header:fh(d)},full_header_literal:fh(b)===fh(d),whole_declaration_literal:b.full_declaration===d.full_declaration};});
  const line=I.repair_lineage.find(r=>H.equal(r.source,v.after));
  return{key:line.module.split(".").pop(),module:line.module,before:v.before,after:v.after,driver:line.driver,source_inverse:w.pin,current_API:line.API,current_full_peer:line.full_peer,all_headers_literal:rows.every(r=>r.full_header_literal),non_theorem_definitions_literal:rows.filter(r=>!/\btheorem\b/.test(r.before.full_header)).every(r=>r.whole_declaration_literal),rows};
 });
 
 const previous=JSON.parse(I.prior_parent_bindings.raw);
 parentBindings.retained_native47_parent_peer=I.prior_parent_peer.pin;
 parentBindings.retained_native47_qualification=I.prior_supplier.pin;
 parentBindings.previous_effective_contract_bindings=contractBindings.filter(r=>previous.contracts.some(p=>p.consumer_module===r.consumer_module&&H.equal(p.retained_consumer_API,r.retained_consumer_API)&&p.qualified_name===r.qualified_name)).map(r=>{
   const p=previous.contracts.find(p=>p.consumer_module===r.consumer_module&&H.equal(p.retained_consumer_API,r.retained_consumer_API)&&p.qualified_name===r.qualified_name);
   if(p.current_contract.full_header!==r.current_contract.full_header)throw Error("prior effective header changed "+r.qualified_name);
   return{consumer_index:r.consumer_index,consumer_module:r.consumer_module,contract_index:r.contract_index,qualified_name:r.qualified_name,prior_effective_contract:p.current_contract,current_contract:r.current_contract,prior_owner:p.current_owner,current_owner:r.current_owner,full_header_literal:true,whole_declaration_literal:p.current_contract.full_declaration===r.current_contract.full_declaration,source_rebound:!H.equal(p.current_contract.source,r.current_contract.source)};
 });
 parentBindings.retained_fourclock_effective_parent={packet:I.four_overlay.pin,peer:I.four_overlay_peer.pin,current_parent_peer_join:I.four_budget_peer_join.pin,primary_API_retained:true};
 qualification.retained_native47_parent_interfaces={packet:I.prior_parent_bindings.pin,qualification:I.prior_supplier.pin,peer:I.prior_parent_peer.pin};
 qualification.fourclock_effective_parent=parentBindings.retained_fourclock_effective_parent;
 qualification.repaired_parent_interfaces=H.textPin(JSON.stringify(parentBindings,null,2)+"\n");
 targetBindings.counts=qualification.counts;
 return{qualification,parentBindings,targetBindings};
}
