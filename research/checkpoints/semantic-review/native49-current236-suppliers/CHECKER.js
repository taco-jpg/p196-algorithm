
function checkNative49Current236Supplier(I,O,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true}),clone=x=>JSON.parse(JSON.stringify(x));
 const same=(a,b)=>H.equal(a,b),imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...H.maskLean(s).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const fh=d=>{const i=d.full_declaration.indexOf(" := by");return /\btheorem\b/.test(d.full_header)&&i>=0?d.full_declaration.slice(0,i):d.full_header;};
 const whole=(w,n)=>ck("whole."+n,typeof w?.raw==="string"&&same(H.textPin(w.raw),w.pin));
 for(const[k,w]of Object.entries(I.authority))whole(w,"authority."+k);
 for(const k of ["fixed_tuple","exact_selectors","retained_seed","original_manifest48","recovery_entry","uninvoked_binding","prior_parent_bindings","prior_parent_peer","repair_original","repair_core_peer","projection_checker"])whole(I[k],k);
 for(const[k,w]of Object.entries(O))whole(w,"output."+k);
 for(const[i,w]of I.owner_sources.entries())whole(w,"owner."+i);
 const Q=JSON.parse(O.qualification.raw),B=JSON.parse(O.parentBindings.raw),T=JSON.parse(O.targetBindings.raw),P=JSON.parse(I.authority.PROVIDERS.raw).providers,C=JSON.parse(I.authority.CURRENT.raw),R=JSON.parse(I.authority.RATIFICATION.raw),A=JSON.parse(I.authority.ADOPTION.raw);
 const targets=JSON.parse(I.exact_selectors.raw).build_order,fixed=JSON.parse(I.fixed_tuple.raw),un=JSON.parse(I.uninvoked_binding.raw),prior=JSON.parse(I.prior_parent_bindings.raw);
 ck("authority.provider_count",P.length===236);ck("authority.exclusions",C.count===1194&&C.excluded_source_ids.length===1194);
 ck("authority.ratified_providers",same(R.providers,I.authority.PROVIDERS.pin));ck("authority.ratified_current",same(R.current,I.authority.CURRENT.pin));ck("authority.ratified_adoption",same(R.adoption,I.authority.ADOPTION.pin));
 ck("authority.status",R.status==="ROOT_RATIFIED_NATIVE48_THREE_SOURCE_AND_TYPE_ADMISSIONS_BY_SEPARATE_RECONCILIATION");
 ck("authority.first233",R.first233_complete_rows_literal===true);ck("authority.unknown",R.original_adopter_outcome==="UNKNOWN"&&R.original_adopter_replay_authorized===false);
 ck("authority.recovery_entry",same(R.actual_reconciliation_entry,I.recovery_entry.pin));
 ck("selection.count",targets.length===18&&I.subjects.length===18&&Q.targets.length===18);
 ck("selection.same_exact_pin",same(Q.exact_current_target_selectors,I.exact_selectors.pin)&&same(B.exact_current_target_selectors,I.exact_selectors.pin)&&same(T.exact_current_target_selectors,I.exact_selectors.pin));
 const pmap=Object.fromEntries(P.map((r,i)=>[r.module,{row:r,index:i}])),selected=Object.fromEntries(I.subjects.map(s=>[s.module,s])),owners=Object.fromEntries(I.owner_sources.map(w=>[w.pin.git_blob,w]));
 const pool={...owners,...Object.fromEntries(I.subjects.map(s=>[s.source.pin.git_blob,s.source]))};
 const excluded=new Set(C.excluded_source_ids),providerSources=new Set(P.map(p=>p.source.git_blob));
 let projectionComparisons=0;
 for(const s of I.subjects){
  const t=targets[s.index],q=Q.targets[s.index],pr=JSON.parse(s.projection.raw),v=pr.projection,peer=JSON.parse(s.peer.raw),sub=peer.subject||peer;
  for(const k of ["source","driver","peer","projection"])whole(s[k],"subject."+s.index+"."+k);
  ck("subject."+s.index+".index",t.index===s.index&&q.index===s.index&&v.index===s.index);
  ck("subject."+s.index+".module",t.module===s.module&&q.module===s.module&&v.module===s.module);
  for(const[k,expected]of [["source",t.source],["driver",t.public_type_audit.source],["API",t.api],["peer",t.peer]])ck("subject."+s.index+"."+k,same(s[k].pin,expected)&&same(q[k],expected)&&same(v[k],expected));
  ck("subject."+s.index+".closure",same(s.closure.pin,q.closure)&&same(s.closure.pin,v.closure));
  ck("subject."+s.index+".API_projection_whole_pass",pr.findings.length===0&&pr.comparisons===pr.checks.length&&pr.checks.every(x=>x.ok===true));
  projectionComparisons+=pr.comparisons;
  ck("subject."+s.index+".imports",same(imports(s.source.raw),t.imports)&&same(t.imports,q.imports)&&same(q.imports,v.imports));
  const sa=audits(s.source.raw),da=audits(s.driver.raw),qa=sa.map(a=>a.includes(".")?a:t.namespace+"."+a);
  ck("subject."+s.index+".ordered_audits",same(qa,da)&&same(da,t.audits)&&same(da,q.ordered_audits)&&same(da,v.ordered_audits));
  ck("subject."+s.index+".raw_source_audits",same(sa,q.raw_source_audits)&&same(sa,v.raw_source_audits));
  ck("subject."+s.index+".public_types",q.public_type_count===t.public_type_audit.public_type_count&&same(q.complete_public_types,v.complete_public_types)&&v.complete_public_types.length===q.public_type_count);
  ck("subject."+s.index+".driver_commands",[...H.maskLean(s.driver.raw).matchAll(/^\s*(?:#check\b|example\b)/gm)].length===q.public_type_count);
  ck("subject."+s.index+".peer_status",peer.status===t.peer_status&&peer.status===q.peer_status&&same(peer.findings,[]));
  ck("subject."+s.index+".peer_identity",same(sub.source,s.source.pin)&&same(sub.driver,s.driver.pin)&&same(sub.API,s.API.pin)&&(sub.module===undefined||sub.module===s.module));
  ck("subject."+s.index+".selector_paths",same(q.source_text_paths,[t.api_source_text_path])&&same(q.driver_text_paths,[t.api_driver_text_path])&&same(q.ordered_audit_paths,[t.api_ordered_audits_path])&&q.peer_identity_layout===t.peer_identity_layout);
  ck("subject."+s.index+".fresh",!excluded.has(s.source.pin.git_blob)&&!providerSources.has(s.source.pin.git_blob));
  for(const d of t.imports.filter(d=>d.startsWith("P196.")))ck("subject."+s.index+".ordered_import."+d,!!pmap[d]||!!selected[d]&&selected[d].index<s.index);
 }
 ck("projection.total",projectionComparisons===1393);
 ck("counts.fixed",Q.counts.sources===18&&Q.counts.source_bytes===168697&&Q.counts.driver_bytes===28157&&Q.counts.full_public_types===64&&Q.counts.ordered_audits===58);
 ck("counts.targets",same(Q.counts,T.counts));
 ck("closure.counts",Q.qualified_suppliers.length===58&&Q.selected_pending_suppliers.length===18&&Q.counts.effective_modules===76);
 const nodes=new Map(),edges=[],standard=[];
 function walk(m){if(nodes.has(m))return;const s=selected[m],pr=pmap[m];if(!s&&!pr){ck("closure.unresolved."+m,false);return;}const w=s?s.source:pool[pr.row.source.git_blob];if(!w){ck("closure.missing_source."+m,false);return;}const n={module:m,source:w.pin,imports:imports(w.raw),selected:!!s,index:s?s.index:pr.index};nodes.set(m,n);for(const d of n.imports)if(d.startsWith("P196.")){walk(d);edges.push({from:m,to:d,kind:"PROJECT_IMPORT",source:selected[d]?.source.pin||pmap[d]?.row.source});}else standard.push({from:m,to:d,kind:"STANDARD_LIBRARY_IMPORT"});}
 I.subjects.forEach(s=>walk(s.module));
 ck("closure.all_nodes",nodes.size===76&&Q.qualified_suppliers.every(n=>nodes.has(n.module))&&Q.selected_pending_suppliers.every(n=>nodes.has(n.module)));
 ck("closure.project_edges",same(edges,Q.project_edges));ck("closure.standard_edges",same(standard,Q.standard_edges));
 for(const n of Q.qualified_suppliers){
  const p=pmap[n.module],w=pool[n.source.git_blob];
  ck("qualified."+n.module+".row",!!p&&p.index===n.provider_index&&same(p.row,n.provider_row));
  ck("qualified."+n.module+".source_object",same(n.source,p.row.source)&&same(n.object,p.row.object));
  ck("qualified."+n.module+".full_source",!!w&&w.raw===n.full_source_utf8&&same(H.textPin(n.full_source_utf8),n.source));
  ck("qualified."+n.module+".imports",same(imports(n.full_source_utf8),n.imports)&&(!Array.isArray(p.row.imports)||same(p.row.imports,n.imports)));
 }
 for(const n of Q.selected_pending_suppliers){
  const s=selected[n.module];ck("pending."+n.module+".selected",!!s&&s.index===n.selected_index&&same(s.source.pin,n.source)&&same(s.driver.pin,n.driver)&&same(s.API.pin,n.API)&&same(s.peer.pin,n.peer)&&same(s.closure.pin,n.closure));
 }
 for(const s of Q.subjects){
  const t=Q.targets[s.index],seen=new Set(),list=[];function go(m){if(seen.has(m))return;seen.add(m);for(const d of nodes.get(m).imports)if(d.startsWith("P196."))go(d);list.push(m);}go(s.module);
  ck("family."+s.index+".cone",same(list,t.effective_closure_modules)&&s.counts.total===list.length);
  ck("family."+s.index+".partition",s.qualified.length+s.pending.length+1===list.length&&new Set([...s.qualified,...s.pending].map(n=>n.module)).size===list.length-1);
  for(const n of s.qualified)ck("family."+s.index+".qualified."+n.module,same(n.source,pmap[n.module].row.source)&&same(n.object,pmap[n.module].row.object)&&same(n.record,pmap[n.module].row)&&same(n.qualification.authority,I.authority.PROVIDERS.pin)&&n.qualification.provider_index===pmap[n.module].index);
  for(const n of s.pending)ck("family."+s.index+".pending."+n.module,n.selected_index<s.index&&same(n.source,selected[n.module].source.pin)&&same(n.API,selected[n.module].API.pin)&&same(n.peer,selected[n.module].peer.pin));
 }
 let headers=0,bodies=0,rebound=0;
 for(const r of B.contracts){
  const s=I.subjects[r.consumer_index],pr=JSON.parse(s.projection.raw).projection,h=pr.contracts[r.contract_index],c=r.current_contract,n=nodes.get(c.module||c.owner_module),w=pool[c.source.git_blob];
  const z="contract."+r.consumer_index+"."+r.contract_index;
  ck(z+".frozen_API_row",same(h,r.historical_contract)&&same(r.retained_consumer_API,s.API.pin));
  ck(z+".current_source",!!n&&same(c.source,n.source)&&!!w);
  ck(z+".full_slice",!!w&&w.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  ck(z+".byte_extents",!!w&&H.utf8(w.raw.slice(0,c.source_start_utf16)).length===c.source_start_byte&&H.utf8(w.raw.slice(0,c.source_end_utf16)).length===c.source_end_byte);
  ck(z+".header_literal",c.full_header===h.full_header&&r.header_literal===true);headers+=Number(c.full_header===h.full_header);
  ck(z+".identities",same(H.textPin(c.full_header),c.header_identity)&&same(H.textPin(c.full_declaration),c.declaration_identity));
  ck(z+".flags",c.private===h.private&&c.visibility===h.visibility&&c.kind===h.kind);
  const body=h.full_declaration===c.full_declaration;
  ck(z+".body_flag",body===r.body_literal);bodies+=Number(body);
  const changed=!same(h.source,c.source);ck(z+".rebound_flag",changed===r.source_rebound);rebound+=Number(changed);
  if(!body){const p=prior.contracts.find(p=>p.consumer_module===s.module&&p.qualified_name===r.qualified_name);ck(z+".prior_reviewed_body",!!p&&p.current_contract.full_declaration===c.full_declaration&&p.current_contract.full_header===c.full_header&&same(r.prior_effective_binding.peer,I.prior_parent_peer.pin));}
  if(n?.selected)ck(z+".pending_owner",r.current_owner.selected_index===n.index&&same(c.current_qualification.peer,selected[n.module].peer.pin));
  else ck(z+".qualified_owner",r.current_owner.provider_index===n?.index&&same(c.current_qualification.authority,I.authority.PROVIDERS.pin)&&same(c.current_qualification.object,pmap[n.module].row.object));
 }
 ck("contracts.counts",B.contracts.length===212&&headers===212&&bodies===211&&rebound===8&&same(B.counts,{contracts:212,rebound_contracts:8,headers_literal:212,whole_bodies_literal:211,reviewed_changed_bodies:1}));
 ck("contracts.rebound_exact",same(B.rebound_contracts,B.contracts.filter(r=>r.source_rebound)));
 for(const s of I.subjects){const p=JSON.parse(s.projection.raw).projection;ck("contracts.path."+s.index,same(B.contract_paths.find(x=>x.selected_index===s.index),{selected_index:s.index,module:s.module,API:s.API.pin,path:p.contract_path}));}
 ck("contracts.prior_preserved",same(B.retained_native48_parent_interfaces,I.prior_parent_bindings.pin)&&same(B.retained_native48_parent_peer,I.prior_parent_peer.pin)&&same(B.retained_native48_qualification,I.prior_supplier.pin));
 ck("contracts.Four_overlay",same(B.retained_fourclock_effective_parent,prior.retained_fourclock_effective_parent)&&same(Q.fourclock_effective_parent,prior.retained_fourclock_effective_parent));
 for(const r of B.previous_effective_contract_bindings){ck("prior_effective."+r.consumer_index+"."+r.contract_index+".header",r.full_header_literal===true&&r.prior_effective_contract.full_header===r.current_contract.full_header);ck("prior_effective."+r.consumer_index+"."+r.contract_index+".body",r.whole_declaration_literal===true&&r.prior_effective_contract.full_declaration===r.current_contract.full_declaration);}
 function checkInverse(w,role,i){
  whole(w,"repair."+role+"."+i);const v=JSON.parse(w.raw),old=JSON.parse(I.repair_original.raw).repairs[i][role];
  ck("repair."+role+"."+i+".origin",same(v.original_whole_inverse,I.repair_original.pin)&&same(v.before,old.before)&&same(v.after,old.after)&&v.full_before_utf8===old.before_utf8&&v.full_after_utf8===old.after_utf8&&same(v.regions,old.regions));
  ck("repair."+role+"."+i+".whole_identities",same(H.textPin(v.full_before_utf8),v.before)&&same(H.textPin(v.full_after_utf8),v.after));
  let raw=v.full_before_utf8,delta=0;
  for(const[r,q]of v.regions.entries()){const at=q.offset_utf16+delta;ck("repair."+role+"."+i+".forward_slice."+r,raw.slice(at,at+q.before.length)===q.before);raw=raw.slice(0,at)+q.after+raw.slice(at+q.before.length);delta+=q.after.length-q.before.length;}
  ck("repair."+role+"."+i+".forward",raw===v.full_after_utf8);
  for(const[r,q]of [...v.regions].reverse().entries()){const at=q.offset_utf16+v.regions.filter(z=>z.offset_utf16<q.offset_utf16).reduce((n,z)=>n+z.after.length-z.before.length,0);ck("repair."+role+"."+i+".reverse_slice."+r,raw.slice(at,at+q.after.length)===q.after);raw=raw.slice(0,at)+q.before+raw.slice(at+q.after.length);}
  ck("repair."+role+"."+i+".reverse",raw===v.full_before_utf8);
  return v;
 }
 I.repair_documents.forEach((w,i)=>checkInverse(w,"source",i));
 I.repair_driver_documents.forEach((w,i)=>checkInverse(w,"driver",i));
 ck("repair.interfaces",B.repair_interfaces.length===2);
 for(const[i,r]of B.repair_interfaces.entries()){
  const v=JSON.parse(I.repair_documents[i].raw),ds0=H.contractDeclarations(v.full_before_utf8),ds1=H.contractDeclarations(v.full_after_utf8),line=I.repair_lineage[i],s=I.subjects[line.selected_index];
  ck("repair.interface."+i+".pins",same(r.before,v.before)&&same(r.after,s.source.pin)&&same(r.driver,s.driver.pin)&&same(r.current_API,s.API.pin)&&same(r.current_full_peer,s.peer.pin)&&same(r.source_inverse,I.repair_documents[i].pin)&&same(r.driver_inverse,I.repair_driver_documents[i].pin));
  ck("repair.interface."+i+".count",r.rows.length===ds0.length&&r.rows.length===ds1.length&&r.rows.length===(i===0?1:16));
  for(const z of r.rows){const a=ds0.find(d=>d.name===z.name),b=ds1.find(d=>d.name===z.name);ck("repair.interface."+i+"."+z.name+".whole",same({...a,full_header:fh(a)},z.before)&&same({...b,full_header:fh(b)},z.after));ck("repair.interface."+i+"."+z.name+".header",z.full_header_literal===true&&fh(a)===fh(b)&&a.private===b.private);}
  const changed=r.rows.filter(x=>!x.whole_declaration_literal);
  ck("repair.interface."+i+".exact_changed_rows",i===0?changed.length===0:changed.length===1&&changed[0].name==="pack_bits"&&changed[0].before.private===true&&changed[0].after.private===true);
  ck("repair.interface."+i+".defs_and_headers",r.all_headers_literal===true&&r.non_theorem_definitions_literal===true);
 }
 const g0=JSON.parse(I.repair_documents[0].raw),gd=JSON.parse(I.repair_driver_documents[0].raw);
 ck("repair.Growth.V_only",g0.regions.length===1&&gd.regions.length===1&&g0.regions[0].before==="open DecimalQuantitativeMass\n"&&gd.regions[0].before===g0.regions[0].before&&g0.regions[0].after===g0.regions[0].before+"open P196.OriginalArithmeticGuard (V)\n"&&gd.regions[0].after===g0.regions[0].after);
 ck("repair.core_peer",JSON.parse(I.repair_core_peer.raw).findings.length===0);
 ck("uninvoked.input",same(Q.retained_native48_uninvoked.input,I.uninvoked_binding.pin)&&same(Q.retained_native48_uninvoked.subjects,un.subjects));
 ck("uninvoked.exact_indices",same(un.subjects.map(s=>[s.selected_index,s.prior_native48_index]),[[1,2],[2,5],[4,7],[5,8]]));
 for(const s of un.subjects){
  const t=targets[s.selected_index],member=I.uninvoked_members.find(m=>m.selected_index===s.selected_index).document;
  whole(member,"uninvoked."+s.selected_index);
  ck("uninvoked."+s.selected_index+".whole_record",same(member.pin,s.original_uninvoked.pin)&&same(JSON.parse(member.raw),s.original_uninvoked.record));
  ck("uninvoked."+s.selected_index+".source_driver",same(s.source,t.source)&&same(s.driver,t.public_type_audit.source));
  ck("uninvoked."+s.selected_index+".disposition",s.original_uninvoked.record.status==="EXPLICIT_UNINVOKED"&&s.original_uninvoked.record.compiler_invocations===0&&s.original_uninvoked.record.index===s.prior_native48_index);
 }
 const reconstructed=buildNative49SupplierBinding(I,H);
 ck("builder.reproduce_qualification",same(reconstructed.qualification,Q));ck("builder.reproduce_parent_bindings",same(reconstructed.parentBindings,B));ck("builder.reproduce_target_bindings",same(reconstructed.targetBindings,T));
 ck("execution.zero",Q.native_invocations===0&&Q.source_compiler_invocations===0&&Q.imported_driver_invocations===0&&Q.ref_mutations===0&&B.native_invocations===0);
 return{schema:"P196_NATIVE49_CURRENT236_SUPPLIER_STATIC_CHECKS_V1",status:checks.every(x=>x.ok)?"PASS":"FAIL",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks,projection_stage:{whole_API_projection_documents:18,comparisons:projectionComparisons,findings:[],checker:I.projection_checker.pin},counts:Q.counts,parent_counts:B.counts,execution:{native:0,compiler:0,driver:0,graph_enumeration:0,historical_helpers:0,controller:0,observer:0,adopter:0,recovery:0,ref_mutations:0}};
}
