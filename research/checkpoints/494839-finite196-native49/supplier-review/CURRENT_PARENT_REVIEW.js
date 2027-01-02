function reviewNative49CurrentParentBase(I,H){
 const checks=[],findings=[],c=(v,t,n)=>{checks.push({topic:t,check:n,pass:!!v});if(!v)findings.push({topic:t,check:n});};
 const P=JSON.parse(I.parent.raw),B=JSON.parse(I.qualification_base.raw),T=JSON.parse(I.target_bindings.raw),F=JSON.parse(I.fixed_tuple.raw),S=JSON.parse(I.fixed_selectors.raw),A=JSON.parse(I.providers.raw),C=JSON.parse(I.current.raw),R=JSON.parse(I.ratification.raw),old=JSON.parse(I.prior_parent.raw);
 for(const[k,w]of Object.entries({parent:I.parent,qualification_base:I.qualification_base,target_bindings:I.target_bindings,fixed_tuple:I.fixed_tuple,fixed_selectors:I.fixed_selectors,providers:I.providers,current:I.current,ratification:I.ratification,prior_parent:I.prior_parent,prior_peer:I.prior_peer,uninvoked:I.uninvoked}))c(H.equal(H.textPin(w.raw),w.pin),"whole-identity","complete "+k);
 const authority=F.authority,actual=new Map(A.providers.map((r,i)=>[r.module,{row:r,index:i}])),fixed=new Map(F.rows.map(r=>[r.module,r]));
 c(H.equal(P.authority,authority)&&H.equal(B.authority,authority)&&H.equal(T.authority,authority),"authority","literal actual236 authority");
 c(H.equal(B.repaired_parent_interfaces,I.parent.pin)&&H.equal(B.root_selection,I.fixed_tuple.pin)&&H.equal(T.root_selection,I.fixed_tuple.pin),"component-joins","whole parent and fixed tuple pins");
 c(H.equal(P.exact_current_target_selectors,I.fixed_selectors.pin)&&H.equal(B.exact_current_target_selectors,I.fixed_selectors.pin)&&H.equal(T.exact_current_target_selectors,I.fixed_selectors.pin),"component-joins","exact generic selectors");
 c(H.equal(P.retained_native48_parent_interfaces,I.prior_parent.pin)&&H.equal(P.retained_native48_parent_peer,I.prior_peer.pin),"retained-history","exact prior parent packet and full peer");
 c(H.equal(P.retained_fourclock_effective_parent,old.retained_fourclock_effective_parent),"retained-history","complete FourClock effective-parent overlay retained");
 c(H.equal(P.counts,{contracts:212,rebound_contracts:8,headers_literal:212,whole_bodies_literal:211,reviewed_changed_bodies:1}),"contracts","exact literal and changed counts");
 c(B.qualified_suppliers.length===58&&B.selected_pending_suppliers.length===18,"authority","58 qualified and18 pending owners");
 const owners=new Map();
 for(const n of B.qualified_suppliers){
  const p=actual.get(n.module);
  c(!!p&&n.status==="QUALIFIED_ACTUAL236"&&n.provider_index===p.index,"authority","qualified owner index "+n.module);
  c(!!p&&H.equal(n.provider_row,p.row)&&H.equal(n.source,p.row.source)&&H.equal(n.object,p.row.object),"authority","whole actual provider row "+n.module);
  c(H.equal(H.textPin(n.full_source_utf8),n.source),"whole-identity","whole qualified source "+n.module);
  c(H.equal([...H.maskLean(n.full_source_utf8).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),n.imports),"closure","qualified source imports "+n.module);
  owners.set(n.module,n);
 }
 for(const n of B.selected_pending_suppliers){
  const f=fixed.get(n.module),w=I.selected_sources[n.selected_index];
  c(!!f&&n.status==="SELECTED_FRESH_NATIVE49_PENDING"&&n.selected_index===f.index,"pending-owners","exact selected owner "+n.module);
  c(!!f&&["source","driver","API","closure","peer"].every(k=>H.equal(n[k],f[k])),"pending-owners","full pending tuple "+n.module);
  c(!!w&&H.equal(H.textPin(w.raw),n.source),"whole-identity","whole selected source "+n.module);
  owners.set(n.module,{...n,full_source_utf8:w.raw});
 }
 c(owners.size===76,"closure","exact unique76-node closure");
 const expectedEdges=[],standard=[];
 for(const n of owners.values())for(const m of n.imports){if(m.startsWith("P196.")){c(owners.has(m),"closure","all project imports resolved "+n.module+" -> "+m);expectedEdges.push({from:n.module,to:m,kind:"PROJECT_IMPORT",source:owners.get(m)?.source});}else standard.push({from:n.module,to:m,kind:"STANDARD_LIBRARY_IMPORT"});}
 const sort=x=>[...x].sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
 c(H.equal(sort(expectedEdges),sort(B.project_edges))&&B.project_edges.length===109,"closure","exact109 project edges");
 c(H.equal(sort(standard),sort(B.standard_edges))&&B.standard_edges.length===3,"closure","exact three standard imports");
 const cone=m=>{const seen=new Set(),active=new Set(),out=[];function go(x){if(active.has(x))throw Error("cycle "+x);if(seen.has(x))return;active.add(x);seen.add(x);for(const z of owners.get(x).imports)if(z.startsWith("P196."))go(z);active.delete(x);out.push(x);}go(m);return out;};
 c(H.equal(T.targets,B.targets),"component-joins","whole18 target rows identical");
 c(T.targets.length===18&&P.subjects.length===18&&P.contract_paths.length===18,"component-joins","exact18 subject/path rows");
 for(const t of T.targets){
  const f=F.rows[t.index],s=B.subjects[t.index],sel=S.build_order[t.index];
  c(t.module===f.module&&["source","driver","API","closure","peer"].every(k=>H.equal(t[k],f[k])),"targets","target current tuple "+t.index);
  c(H.equal(P.subjects[t.index],{index:f.index,module:f.module,source:f.source,driver:f.driver,API:f.API,peer:f.peer}),"targets","parent subject "+t.index);
  c(t.peer_status===f.peer_status&&s.peer_status===f.peer_status,"pending-owners","exact target-specific peer status "+t.index);
  c(H.equal(t.source_text_paths,[sel.api_source_text_path])&&H.equal(t.driver_text_paths,[sel.api_driver_text_path])&&H.equal(t.ordered_audit_paths,[sel.api_ordered_audits_path]),"targets","exact three API paths "+t.index);
  c(H.equal(t.imports,f.imports)&&H.equal(t.ordered_audits,f.audits)&&t.public_type_count===f.public_type_count,"targets","source/types/audits "+t.index);
  c(t.native_status==="UNINVOKED_CURRENT_SOURCE"&&t.frozen_API_retained===true&&t.source_and_driver_retained===true&&!C.excluded_source_ids.includes(t.source.git_blob)&&!actual.has(t.module),"pending-owners","fresh uninvoked own source "+t.index);
  const cl=cone(t.module);c(H.equal(cl,t.effective_closure_modules),"closure","full transitive cone "+t.index);
  c(H.equal(s.qualified.map(x=>x.module),cl.filter(x=>x!==t.module&&owners.get(x).status==="QUALIFIED_ACTUAL236"))&&H.equal(s.pending.map(x=>x.module),cl.filter(x=>x!==t.module&&owners.get(x).status==="SELECTED_FRESH_NATIVE49_PENDING")),"closure","complete qualified/pending partition "+t.index);
  c(H.equal(s.counts,{qualified:s.qualified.length,pending:s.pending.length,own:1,total:cl.length})&&s.own_status==="SOURCE_ONLY_UNCOMPILED","pending-owners","honest per-subject scope "+t.index);
  for(const p of s.pending){const f2=fixed.get(p.module);c(p.selected_index<t.index&&p.status==="REVIEWED_PENDING_NATIVE_SAME_SELECTION"&&["source","driver","API","peer","closure"].every(k=>H.equal(p[k],f2[k]))&&p.peer_status===f2.peer_status,"pending-owners","exact earlier same-batch supplier "+t.index+" "+p.module);}
  for(const q of s.qualified){const p=actual.get(q.module);c(!!p&&H.equal(q.record,p.row)&&H.equal(q.source,p.row.source)&&H.equal(q.object,p.row.object)&&q.qualification.provider_index===p.index&&H.equal(q.qualification.authority,authority.providers),"authority","exact qualified family supplier "+t.index+" "+q.module);}
 }
 const changes=[];
 for(const row of P.contracts){
  const x=row.current_contract,h=row.historical_contract,n=owners.get(row.current_owner.module),tag=row.consumer_index+"/"+row.contract_index+" "+row.qualified_name;
  c(!!n&&H.equal(x.source,n.source)&&H.equal(row.current_owner.source,n.source),"contracts","current owner source "+tag);
  c(n.full_source_utf8.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration,"contracts","current complete UTF16 declaration "+tag);
  c(H.utf8(n.full_source_utf8.slice(0,x.source_start_utf16)).length===x.source_start_byte&&H.utf8(n.full_source_utf8.slice(0,x.source_end_utf16)).length===x.source_end_byte,"contracts","current UTF8 extents "+tag);
  c(H.equal(H.textPin(x.full_header),x.header_identity)&&H.equal(H.textPin(x.full_declaration),x.declaration_identity),"contracts","current complete header and declaration hashes "+tag);
  c(x.full_declaration.startsWith(x.full_header)&&x.full_header===h.full_header&&row.header_literal===true,"contracts","literal entire current header "+tag);
  if(x.kind==="theorem"&&x.full_declaration.includes(" := by"))c(x.full_header===x.full_declaration.slice(0,x.full_declaration.indexOf(" := by")),"contracts","complete theorem header through result lets "+tag);
  c(row.body_literal===(x.full_declaration===h.full_declaration)&&row.source_rebound===!H.equal(x.source,h.source),"contracts","honest body and source flags "+tag);
  if(n.status==="QUALIFIED_ACTUAL236"){const p=actual.get(n.module);c(x.current_qualification.status==="QUALIFIED_ACTUAL236"&&H.equal(x.current_qualification.authority,authority.providers)&&H.equal(x.current_qualification.path,["providers",p.index])&&H.equal(x.current_qualification.object,p.row.object),"authority","current qualified contract owner "+tag);}
  else c(x.current_qualification.status==="REVIEWED_PENDING_NATIVE_SAME_SELECTION"&&x.current_qualification.selected_index<row.consumer_index&&["source","driver","API","peer"].every(k=>H.equal(x.current_qualification[k],n[k])),"pending-owners","current pending contract owner "+tag);
  if(!row.body_literal)changes.push(row);
  if(row.prior_effective_binding){const previous=old.contracts.find(p=>p.consumer_module===row.consumer_module&&p.qualified_name===row.qualified_name);c(!!previous&&H.equal(row.prior_effective_binding.packet,I.prior_parent.pin)&&H.equal(row.prior_effective_binding.peer,I.prior_peer.pin)&&previous.current_contract.full_header===x.full_header&&previous.current_contract.full_declaration===x.full_declaration,"retained-history","whole prior effective body retained "+tag);}
 }
 c(changes.length===1&&changes[0].qualified_name==="P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_return"&&changes[0].current_owner.status==="QUALIFIED_ACTUAL236"&&changes[0].current_contract.source.git_blob==="4531d6bf518a16052b2a629e970804b2a8ea1adf","retained-history","only previously accepted InfiniteCore used-body difference");
 c(H.equal(P.rebound_contracts,P.contracts.filter(r=>r.source_rebound))&&P.rebound_contracts.length===8,"contracts","exact eight source rebindings");
 c(P.previous_effective_contract_bindings.length===67&&P.previous_effective_contract_bindings.every(x=>x.full_header_literal&&x.whole_declaration_literal),"retained-history","all67 previous effective headers and bodies literal");
 for(const r of P.repair_interfaces){
  const inv=JSON.parse(I.repair_inverses[r.module].raw);
  c(H.equal(H.textPin(inv.full_before_utf8),r.before)&&H.equal(H.textPin(inv.full_after_utf8),r.after),"repair-interfaces","both complete inverse identities "+r.module);
  c(H.equal(I.repair_inverses[r.module].pin,r.source_inverse),"repair-interfaces","exact source inverse "+r.module);
  c(r.all_headers_literal===true&&r.rows.every(x=>x.full_header_literal&&x.before.full_header===x.after.full_header),"repair-interfaces","all full repair headers literal "+r.module);
  for(const x of r.rows){c(inv.full_before_utf8.slice(x.before.source_start_utf16,x.before.source_end_utf16)===x.before.full_declaration&&inv.full_after_utf8.slice(x.after.source_start_utf16,x.after.source_end_utf16)===x.after.full_declaration,"repair-interfaces","whole before/after declaration "+r.module+" "+x.name);c(x.whole_declaration_literal===(x.before.full_declaration===x.after.full_declaration),"repair-interfaces","exact body flag "+r.module+" "+x.name);}
  const delta=r.rows.filter(x=>!x.whole_declaration_literal);
  if(r.module.endsWith("GrowthCalendar"))c(r.rows.length===1&&delta.length===0,"repair-interfaces","Growth opening changes no declaration body");
  else c(r.rows.length===16&&delta.length===1&&delta[0].name==="pack_bits"&&delta[0].after.private===true,"repair-interfaces","Four only private pack_bits body changes");
 }
 c(B.original_adopter_outcome==="UNKNOWN"&&B.original_adopter_replay_authorized===false&&H.equal(B.original_adopter_entry,R.original_adopter_entry)&&H.equal(B.separate_actual_reconciliation,R.actual_reconciliation_entry),"authority","separate actual recovery and unknown original retained");
 c(H.equal(B.retained_native48_uninvoked.subjects,JSON.parse(I.uninvoked.raw).subjects)&&H.equal(B.unchanged_uninvoked_bindings,I.uninvoked.pin),"retained-history","whole four uninvoked bindings retained");
 for(const k of ["source_changes","driver_changes","API_changes","native_invocations"])c(P[k]===0,"scope","parent "+k+" zero");
 return {schema:"P196_NATIVE49_CURRENT_PARENT_DISTINCT_BASE_CHECKS_V1",comparisons:checks.length,topics:[...new Set(checks.map(x=>x.topic))],checks,findings,subject_invocations:0};
}