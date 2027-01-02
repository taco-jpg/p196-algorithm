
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

function checkCurrent233SupplierInventory(I,H){
 const checks=[],findings=[];
 function ok(label,value){const pass=!!value;checks.push({label,ok:pass});if(!pass)findings.push(label);}
 function eq(label,a,b){ok(label,H.equal(a,b));}
 function whole(label,w){eq(label+".whole_identity",H.textPin(w.raw),w.pin);}
 function at(o,path){for(const k of path)o=o[k];return o;}
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...H.maskLean(s).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const out=buildNative48SupplierBinding(I,H),Q=out.qualification,B=out.parentBindings,T=out.targetBindings;
 for(const[k,w]of Object.entries(I.authority))whole("authority."+k,w);
 for(const[k,w]of Object.entries(I.prior229))whole("prior229."+k,w);
 for(const k of ["root_selection","seed","exact_selectors","uninvoked_binding","original47_inventory"])whole(k,I[k]);
 const ps=JSON.parse(I.authority.PROVIDERS.raw),old=JSON.parse(I.prior229.PROVIDERS.raw),cur=JSON.parse(I.authority.CURRENT.raw),oldcur=JSON.parse(I.prior229.CURRENT.raw),rat=JSON.parse(I.authority.RATIFICATION.raw),ad=JSON.parse(I.authority.ADOPTION.raw),root=JSON.parse(I.root_selection.raw),X=JSON.parse(I.exact_selectors.raw);
 eq("actual.provider_pin",I.authority.PROVIDERS.pin.git_blob,"1a48a0d4651e4b3e0bfe5e5f832c462839f112ae");
 eq("actual.current_pin",I.authority.CURRENT.pin.git_blob,"92b8207df04ecebcdb76162b21f6ea06bb3efe41");
 eq("actual.adoption_pin",I.authority.ADOPTION.pin.git_blob,"355ab1c542eb20d0bd409a94be82d65dc0d37d4e");
 eq("actual.ratification_pin",I.authority.RATIFICATION.pin.git_blob,"f5671515130b47ad2b98ce4219812b7a290f8832");
 eq("actual.providers_count",ps.providers.length,233);eq("actual.first229_literal",ps.providers.slice(0,229),old.providers);
 eq("actual.exclusions",cur.count,1189);eq("actual.exclusions_length",cur.excluded_source_ids.length,1189);
 eq("actual.exclusion_sorted_union",cur.excluded_source_ids,[...new Set([...oldcur.excluded_source_ids,...cur.entered_native47.map(r=>r.source.git_blob)])].sort());
 eq("actual.exclusion_ordering",cur.ordering,"SORTED_UNION_PRIOR1183_AND_EXACT_NATIVE47_SOURCE_CONSUMED_MARKERS");
 eq("actual.provider_objects",ps.providers.reduce((a,p)=>a+p.object.bytes,0),134077296);
 for(const k of ["providers","current","adoption"])eq("ratification."+k,rat[k],Q.authority[k]);
 eq("ratification.first229",rat.first229_complete_rows_literal,true);
 eq("ratification.admitted",rat.admitted_modules.length,4);eq("ratification.new_types",rat.counts.new_public_types,13);
 eq("selection.exact_pin",Q.exact_current_target_selectors,I.exact_selectors.pin);
 eq("selection.source_count",I.subjects.length,9);eq("selection.targets_count",X.build_order.length,9);
 eq("selection.source_bytes",Q.counts.source_bytes,51733);eq("selection.driver_bytes",Q.counts.driver_bytes,11131);eq("selection.types",Q.counts.full_public_types,18);eq("selection.audits",Q.counts.ordered_audits,16);
 const subjectBy=Object.fromEntries(I.subjects.map(s=>[s.module,s]));
 const providerBy=Object.fromEntries(ps.providers.map((p,i)=>[p.module,{row:p,index:i}]));
 const sourceBy=Object.fromEntries(I.owner_sources.map(w=>[w.module,w]));
 const observedDecls={};
 for(const w of I.owner_sources){whole("owner."+w.module,w);observedDecls[w.module]=H.contractDeclarations(w.raw);}
 const nodeBy=Object.fromEntries([...Q.qualified_suppliers,...Q.selected_pending_suppliers].map(n=>[n.module,n]));
 eq("closure.modules",Object.keys(nodeBy).length,64);eq("closure.qualified",Q.qualified_suppliers.length,55);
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
   eq("root.module."+i,root.build_order[i].module,s.module);eq("root.source."+i,root.build_order[i].source,s.source.pin);eq("root.driver."+i,root.build_order[i].driver,s.driver.pin);
   eq("selected.source."+i,r.source,s.source.pin);eq("selected.driver."+i,r.public_type_audit.source,s.driver.pin);eq("selected.API."+i,r.api,s.API.pin);eq("selected.peer."+i,r.peer,s.peer.pin);
   eq("selected.namespace."+i,r.namespace,s.module);eq("selected.imports."+i,r.imports,imports(s.source.raw));
   eq("selected.source_text."+i,at(A,r.api_source_text_path),s.source.raw);eq("selected.driver_text."+i,at(A,r.api_driver_text_path),s.driver.raw);
   eq("selected.audit_path."+i,at(A,r.api_ordered_audits_path),r.audits);
   eq("peer.subject_source."+i,P.subject.source,s.source.pin);eq("peer.subject_driver."+i,P.subject.driver,s.driver.pin);eq("peer.subject_API."+i,P.subject.API,s.API.pin);
   eq("peer.status."+i,P.status,r.peer_status);eq("peer.findings."+i,P.findings,[]);eq("peer.standard_shape."+i,r.peer_identity_layout,"SUBJECT");
   ok("peer.literal_completed_static_pending."+i,(/CLOSED/.test(P.status)&&/PENDING_NATIVE/.test(P.status))||(i>=6&&P.status==="COMPLETE_STATIC_SOURCE_TYPE_API_REVIEW_PENDING_EFFECTIVE_PARENT_JOIN_AND_NATIVE"));
   eq("API.subject_source."+i,A.subject.source,s.source.pin);eq("API.subject_driver."+i,A.subject.driver,s.driver.pin);
   eq("types.complete_rows."+i,t.complete_public_types,A.public_types);eq("types.count."+i,A.public_types.length,r.public_type_audit.public_type_count);
   eq("audits.driver."+i,audits(s.driver.raw),r.audits);
   eq("audits.source_projection."+i,audits(s.source.raw).map(n=>n.includes(".")?n:s.module+"."+n),r.audits);
   ok("fresh.not_consumed."+i,!cur.excluded_source_ids.includes(s.source.pin.git_blob));ok("fresh.not_qualified."+i,!ps.providers.some(p=>H.equal(p.source,s.source.pin)));
   eq("closure.frozen_pin."+i,f.closure,s.closure.pin);eq("API.frozen_pin."+i,f.primary_API,s.API.pin);
   eq("closure.subject_members."+i,[...f.qualified.map(q=>q.module),...f.pending.map(p=>p.module),s.module].sort(),[...t.effective_closure_modules].sort());
   eq("closure.subject_count."+i,f.counts.total,t.effective_closure_modules.length);
   const freshDirect=t.direct_dependencies.filter(d=>d.status==="SELECTED_FRESH_NATIVE48_PENDING").map(d=>d.selected_index).sort((a,b)=>a-b);
   eq("closure.direct_selected."+i,freshDirect,X.build_order.filter(x=>r.imports.includes(x.module)).map(x=>x.index).sort((a,b)=>a-b));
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
 eq("contracts.count",B.contracts.length,126);eq("contracts.rebound",B.rebound_contracts.length,7);
 eq("contracts.literal_headers",B.counts.headers_literal,126);eq("contracts.changed_bodies",B.counts.reviewed_changed_bodies,2);
 const changedNames=B.contracts.filter(r=>!r.body_literal).map(r=>r.qualified_name).sort();
 eq("contracts.exact_changed_bodies",changedNames,["P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_return","P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar_with_growth"].sort());
 eq("contracts.paths",B.contract_paths.length,9);
 for(const r of B.contracts){
   const tag=r.consumer_index+"."+r.contract_index,A=JSON.parse(I.subjects[r.consumer_index].API.raw),loc=B.contract_paths[r.consumer_index],historical=at(A,loc.path)[r.contract_index],o=sourceBy[r.current_owner.module],c=r.current_contract;
   eq("contract.historical."+tag,r.historical_contract,historical);
   eq("contract.header_literal."+tag,c.full_header,historical.full_header);
   eq("contract.source."+tag,c.source,o.pin);eq("contract.full_slice."+tag,o.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
   eq("contract.extent_bytes."+tag,[c.source_start_byte,c.source_end_byte],[H.utf8(o.raw.slice(0,c.source_start_utf16)).length,H.utf8(o.raw.slice(0,c.source_end_utf16)).length]);
   eq("contract.header_identity."+tag,H.textPin(c.full_header),c.header_identity);eq("contract.body_identity."+tag,H.textPin(c.full_declaration),c.declaration_identity);
   eq("contract.body_flag."+tag,r.body_literal,c.full_declaration===historical.full_declaration);
   if(r.current_owner.status==="QUALIFIED_ACTUAL233"){const p=ps.providers[r.current_owner.provider_index];eq("contract.qualified_owner."+tag,r.current_owner.source,p.source);}
   else{const s=I.subjects[r.current_owner.selected_index];eq("contract.selected_owner."+tag,r.current_owner.source,s.source.pin);eq("contract.selected_peer."+tag,r.current_owner.peer,s.peer.pin);}
 }
 for(const w of I.repair_documents){
   whole("repair.inverse."+w.pin.git_blob,w);
   const v=JSON.parse(w.raw),line=I.repair_lineage.find(r=>H.equal(r.source,v.after));
   ok("repair.selected_source",!!line);eq("repair.full_before_identity."+line.module,H.textPin(v.full_before_utf8),v.before);eq("repair.full_after_identity."+line.module,H.textPin(v.full_after_utf8),v.after);
   eq("repair.one_region."+line.module,v.regions.length,1);
   const it=B.repair_interfaces.find(r=>r.module===line.module);eq("repair.headers_literal."+line.module,it.all_headers_literal,true);eq("repair.definitions_literal."+line.module,it.non_theorem_definitions_literal,true);
   const pubBefore=H.contractDeclarations(v.full_before_utf8).filter(d=>!d.private).map(d=>d.name),pubAfter=H.contractDeclarations(v.full_after_utf8).filter(d=>!d.private).map(d=>d.name);
   eq("repair.public_names."+line.module,pubBefore,pubAfter);
 }
 const U=JSON.parse(I.uninvoked_binding.raw),inv=JSON.parse(I.original47_inventory.raw);
 eq("uninvoked.count",U.subjects.length,4);
 eq("uninvoked.selected_indexes",U.subjects.map(r=>r.selected_index),[1,2,4,5]);
 eq("uninvoked.original_indexes",U.subjects.map(r=>r.prior_native47_index),[2,4,7,9]);
 for(const r of U.subjects){
   const s=I.subjects[r.selected_index],w=I.uninvoked_members.find(m=>m.selected_index===r.selected_index).document,d=JSON.parse(w.raw);
   whole("uninvoked.member."+r.selected_index,w);eq("uninvoked.source."+r.selected_index,d.source,s.source.pin);eq("uninvoked.module."+r.selected_index,d.module,s.module);
   eq("uninvoked.status."+r.selected_index,d.status,"EXPLICIT_UNINVOKED");eq("uninvoked.zero_compiler."+r.selected_index,d.compiler_invocations,0);
   eq("uninvoked.current_row."+r.selected_index,cur.native47_uninvoked.find(x=>x.index===r.prior_native47_index),r.complete_disposition);
   eq("uninvoked.inventory."+r.selected_index,inv.files.find(x=>x.path===r.original_uninvoked.path)?.pin,w.pin);
 }

 for(const k of ["prior_parent_bindings","prior_parent_peer","four_overlay","four_overlay_peer","four_budget_peer_join","original_manifest47"])whole(k,I[k]);
 const previous=JSON.parse(I.prior_parent_bindings.raw),previousPeer=JSON.parse(I.prior_parent_peer.raw),fo=JSON.parse(I.four_overlay.raw);
 eq("previous.packet_preserved",B.retained_native47_parent_interfaces,I.prior_parent_bindings.pin);
 eq("previous.peer_preserved",B.retained_native47_parent_peer,I.prior_parent_peer.pin);
 eq("previous.qualification_preserved",B.retained_native47_qualification,I.prior_supplier.pin);
 eq("previous.peer_packet",previousPeer.parent_interfaces,I.prior_parent_bindings.pin);
 eq("previous.peer_findings",previousPeer.findings,[]);
 for(const r of B.previous_effective_contract_bindings){
  const p=previous.contracts.find(p=>p.consumer_module===r.consumer_module&&p.qualified_name===r.qualified_name);
  eq("prior_effective.literal."+r.consumer_index+"."+r.contract_index,r.prior_effective_contract,p.current_contract);
  eq("prior_effective.header."+r.consumer_index+"."+r.contract_index,r.current_contract.full_header,p.current_contract.full_header);
  eq("prior_effective.body_flag."+r.consumer_index+"."+r.contract_index,r.whole_declaration_literal,r.current_contract.full_declaration===p.current_contract.full_declaration);
 }
 eq("prior_effective.only_new_proof_change",B.previous_effective_contract_bindings.filter(r=>!r.whole_declaration_literal).map(r=>r.qualified_name),["P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar_with_growth"]);
 const repairChanged=B.repair_interfaces.flatMap(x=>x.rows.filter(r=>!r.whole_declaration_literal).map(r=>({module:x.module,name:r.name,private:r.after.private})));
 eq("repair.exact_public_and_private_theorems",repairChanged,[{module:"P196.OriginalMotifReturnedScalarBoundary",name:"returned_scalar_core_legal_calendar_with_growth",private:false},{module:"P196.OriginalMotifScalarBoundaryReturnBudget",name:"middle_ge",private:true}]);
 for(const w of I.repair_documents){
  const v=JSON.parse(w.raw);let changed=v.full_before_utf8;
  for(const e of [...v.regions].reverse()){eq("inverse.region_slice."+v.after.git_blob,changed.slice(e.old_start_utf16,e.old_start_utf16+e.old_text.length),e.old_text);changed=changed.slice(0,e.old_start_utf16)+e.new_text+changed.slice(e.old_start_utf16+e.old_text.length);}
  eq("inverse.forward_whole."+v.after.git_blob,changed,v.full_after_utf8);
  const line=I.repair_lineage.find(r=>H.equal(r.source,v.after)),oldIndex=line.original_native47_index,manifest=JSON.parse(I.original_manifest47.raw);
  eq("repair.original_selected_source."+oldIndex,manifest.build_order[oldIndex].source,v.before);
  eq("repair.original_selected_driver."+oldIndex,manifest.build_order[oldIndex].public_type_audit.source,line.driver);
  const disposition=ad.source_dispositions.find(r=>r.index===oldIndex);
  eq("repair.measured_rejection."+oldIndex,disposition.status,"SOURCE_REJECTED");
  eq("repair.original_consumed_source."+oldIndex,disposition.source,v.before);
  ok("repair.original_consumed."+oldIndex,cur.excluded_source_ids.includes(v.before.git_blob));
  ok("repair.fresh_not_consumed."+oldIndex,!cur.excluded_source_ids.includes(v.after.git_blob));
 }
 eq("four.primary_API_literal",fo.subject.API,I.subjects[8].API.pin);
 eq("four.parent_source",fo.parent.source,I.subjects[3].source.pin);
 eq("four.parent_API",fo.parent.API,I.subjects[3].API.pin);
 eq("four.overlay_binding_preserved",B.retained_fourclock_effective_parent.packet,I.four_overlay.pin);
 eq("four.overlay_peer_preserved",B.retained_fourclock_effective_parent.peer,I.four_overlay_peer.pin);
 eq("four.current_parent_peer_join",B.retained_fourclock_effective_parent.current_parent_peer_join,I.four_budget_peer_join.pin);
 const fc=B.contracts.filter(r=>r.consumer_index===8&&r.current_owner.module===I.subjects[3].module);
 eq("four.one_budget_contract",fc.length,1);eq("four.public_budget_body_literal",fc[0].body_literal,true);
 eq("four.current_budget_owner",fc[0].current_owner.source,I.subjects[3].source.pin);
 eq("four.current_budget_peer",fc[0].current_owner.peer,I.subjects[3].peer.pin);
 eq("support.two_nonaudited_type_checks",Q.counts.full_public_types-Q.counts.ordered_audits,2);

 eq("qualification.parent_packet",Q.repaired_parent_interfaces,H.textPin(JSON.stringify(B,null,2)+"\n"));
 eq("counts.qualified_refs",Q.counts.qualified_references,Q.subjects.reduce((a,s)=>a+s.qualified.length,0));
 eq("counts.pending_refs",Q.counts.reviewed_pending_references,Q.subjects.reduce((a,s)=>a+s.pending.length,0));
 return{schema:"NATIVE48_ACTUAL233_SUPPLIER_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",qualification_base:H.textPin(JSON.stringify(Q,null,2)+"\n"),parent_bindings:H.textPin(JSON.stringify(B,null,2)+"\n"),target_bindings:H.textPin(JSON.stringify(T,null,2)+"\n"),comparisons:checks.length,checks,findings,counts:Q.counts,source_invocations:0,type_invocations:0,native_invocations:0,scope:"Pure exact current233 supplier, source/API/peer, full declaration-interface and fixed target binding checks. No mathematical proof is rerun and no actual source/controller/observer/adopter is invoked."};
}
