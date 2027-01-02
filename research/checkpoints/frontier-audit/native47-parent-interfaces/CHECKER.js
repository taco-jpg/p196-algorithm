function checkFrontierNative47ParentBindings(I,H) {
 const checks=[],findings=[],ck=(label,ok)=>{checks.push({label,ok:!!ok});if(!ok)findings.push({label});},eq=(a,b)=>H.equal(a,b),sel=(a,p)=>p.reduce((v,k)=>v[k],a);
 const D=I.documents;
 for(const [k,w]of Object.entries(D))ck("Whole immutable "+k,eq(H.textPin(w.raw),w.pin));
 const P=JSON.parse(D.parent.raw),B=JSON.parse(D.base.raw),Q=JSON.parse(D.qualification.raw),T=JSON.parse(D.targets.raw),F=JSON.parse(D.fixed_targets.raw),pool=JSON.parse(D.providers.raw),oldPool=JSON.parse(D.old_providers.raw),current=JSON.parse(D.current.raw),rat=JSON.parse(D.ratification.raw);
 ck("Literal base fields in static-linked qualification",Object.entries(B).every(([k,v])=>eq(v,Q[k])));
 ck("Only static linkage added",eq(Object.keys(Q).filter(k=>!(k in B)).sort(),["static","static_linkage"]));
 ck("Exact frozen ten target binding rows",eq(T.targets,B.targets));
 ck("Exact three current authority documents",eq(P.authority,B.authority)&&eq(P.authority,T.authority)&&eq(P.authority.providers,D.providers.pin)&&eq(P.authority.current,D.current.pin)&&eq(P.authority.adoption,D.adoption.pin)&&eq(P.authority.ratification,D.ratification.pin));
 ck("Root ratification exactly binds current authority",eq(rat.providers,D.providers.pin)&&eq(rat.current,D.current.pin)&&eq(rat.adoption,D.adoption.pin)&&rat.status==="ROOT_RATIFIED_ACTUAL46_FOUR_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL225");
 ck("Entire prior225 rows remain literal",pool.providers.length===229&&oldPool.providers.length===225&&eq(pool.providers.slice(0,225),oldPool.providers));
 ck("Current229 object bytes and exclusions",pool.providers.reduce((n,r)=>n+r.object.bytes,0)===132088400&&current.count===1183&&current.excluded_source_ids.length===1183);
 ck("Historical parent packet retained by exact pin",eq(P.retained_native46_parent_interfaces,D.retained_parent.pin));
 ck("Exact parent packet counts",eq(P.counts,{contracts:171,rebound_contracts:8,headers_literal:171,whole_bodies_literal:169,reviewed_changed_bodies:2}));
 ck("No primary source driver or API mutation",P.source_changes===0&&P.driver_changes===0&&P.API_changes===0&&T.source_changes===0&&T.driver_changes===0&&T.API_changes===0);
 const sources=new Map(),moduleOwners=new Map();
 for(const q of B.qualified_suppliers){
  const pr=pool.providers[q.provider_index];
  ck("Qualified complete provider row "+q.module,!!pr&&eq(q.provider_row,pr)&&q.module===pr.module&&eq(q.source,pr.source)&&eq(q.object,pr.object));
  ck("Qualified embedded whole source "+q.module,eq(H.textPin(q.full_source_utf8),q.source));
  ck("Qualified imports unchanged "+q.module,eq(q.imports,pr.imports));
  sources.set(q.source.git_blob,{raw:q.full_source_utf8,pin:q.source});moduleOwners.set(q.module,q);
 }
 ck("Exactly51 unique qualified suppliers",B.qualified_suppliers.length===51&&moduleOwners.size===51);
 for(const [i,w]of I.selected.entries()){
  const f=F.build_order[i],t=B.targets[i],a=JSON.parse(w.API.raw);
  ck("Whole selected source "+i,eq(H.textPin(w.source.raw),f.source));
  ck("Whole selected API "+i,eq(H.textPin(w.API.raw),f.api));
  ck("Current selected tuple "+i,t.index===i&&t.module===f.module&&eq(t.source,f.source)&&eq(t.driver,f.public_type_audit.source)&&eq(t.API,f.api)&&eq(t.peer,f.peer)&&eq(t.imports,f.imports));
  ck("Whole selected pending supplier "+i,B.selected_pending_suppliers.some(s=>s.selected_index===i&&s.module===f.module&&eq(s.source,f.source)&&eq(s.driver,f.public_type_audit.source)&&eq(s.API,f.api)&&eq(s.peer,f.peer)&&eq(s.imports,f.imports)));
  ck("Own source is unconsumed "+i,!current.excluded_source_ids.includes(f.source.git_blob)&&!pool.providers.some(p=>p.source.git_blob===f.source.git_blob));
  ck("Literal complete public types "+i,eq(t.complete_public_types,a.public_types)&&t.public_type_count===f.public_type_audit.public_type_count&&eq(t.ordered_audits,f.audits));
  sources.set(f.source.git_blob,w.source);moduleOwners.set(f.module,{module:f.module,source:f.source,imports:f.imports,selected_index:i});
 }
 for(const w of I.historical_sources){ck("Whole historical source "+w.pin.git_blob,eq(H.textPin(w.raw),w.pin));sources.set(w.pin.git_blob,w);}
 for(const w of I.repair_inverses)ck("Whole measured source inverse "+w.pin.git_blob,eq(H.textPin(w.raw),w.pin));
 const contractLookup=new Map();
 for(const path of P.contract_paths){
  const f=F.build_order[path.selected_index],w=I.selected[path.selected_index],a=JSON.parse(w.API.raw),rows=sel(a,path.path),cr=P.contracts.filter(r=>r.consumer_index===path.selected_index);
  ck("Exact literal consumer contract path "+path.selected_index,path.module===f.module&&eq(path.API,f.api)&&Array.isArray(rows)&&rows.length===cr.length);
  for(const r of cr){ck("Literal historical contract selector "+path.selected_index+"/"+r.contract_index,eq(rows[r.contract_index],r.historical_contract));contractLookup.set(path.selected_index+"/"+r.contract_index,r);}
 }
 ck("Every selected API has one exact contract path",P.contract_paths.length===10&&new Set(P.contract_paths.map(p=>p.selected_index)).size===10);
 const changed=[];
 for(const r of P.contracts){
  const h=r.historical_contract,c=r.current_contract,o=r.current_owner,hs=sources.get(h.source.git_blob),cs=sources.get(c.source.git_blob),key=r.consumer_index+"/"+r.contract_index;
  ck("Exact consumer subject "+key,r.consumer_module===F.build_order[r.consumer_index].module&&eq(r.retained_consumer_API,F.build_order[r.consumer_index].api));
  ck("Exact declaration names "+key,r.qualified_name===h.qualified_name&&r.qualified_name===c.qualified_name&&h.name===c.name&&h.kind===c.kind);
  ck("Whole historical declaration extent "+key,!!hs&&hs.raw.slice(h.source_start_utf16,h.source_end_utf16)===h.full_declaration&&H.utf8(hs.raw.slice(0,h.source_start_utf16)).length===h.source_start_byte&&H.utf8(hs.raw.slice(0,h.source_end_utf16)).length===h.source_end_byte);
  ck("Whole current declaration extent "+key,!!cs&&cs.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&H.utf8(cs.raw.slice(0,c.source_start_utf16)).length===c.source_start_byte&&H.utf8(cs.raw.slice(0,c.source_end_utf16)).length===c.source_end_byte);
  ck("Exact historical declaration and header digests "+key,eq(H.textPin(h.full_header),h.header_identity)&&eq(H.textPin(h.full_declaration),h.declaration_identity));
  ck("Exact current declaration and header digests "+key,eq(H.textPin(c.full_header),c.header_identity)&&eq(H.textPin(c.full_declaration),c.declaration_identity));
  ck("Full header actually literal "+key,r.header_literal===true&&h.full_header===c.full_header&&h.full_declaration.startsWith(h.full_header)&&c.full_declaration.startsWith(c.full_header));
  ck("Body-literal flag exact "+key,r.body_literal===(h.full_declaration===c.full_declaration));
  ck("Source-rebound flag exact "+key,r.source_rebound===!eq(h.source,c.source));
  ck("Current owner matches exact declaration source "+key,o.module===c.module&&eq(o.source,c.source));
  if(o.status==="QUALIFIED_ACTUAL229"){
   const p=pool.providers[o.provider_index];ck("Actual229 owner row "+key,!!p&&o.module===p.module&&eq(o.source,p.source)&&eq(o.object,p.object));
  }else{
   const t=F.build_order[o.selected_index];ck("Preceding selected owner "+key,o.status==="SELECTED_FRESH_NATIVE47_PENDING"&&!!t&&o.selected_index<r.consumer_index&&o.module===t.module&&eq(o.source,t.source)&&eq(o.driver,t.public_type_audit.source)&&eq(o.API,t.api)&&eq(o.peer,t.peer));
  }
  if(!r.body_literal)changed.push(r.qualified_name);
 }
 ck("Exact two reviewed changed used bodies",eq(changed.sort(),["P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_return","P196.OriginalMotifScalarCoreBoundary.scalar_core_edge_legal"].sort()));
 ck("Exact eight rebound rows",eq(P.rebound_contracts,P.contracts.filter(r=>r.source_rebound))&&P.rebound_contracts.length===8);
 for(const b of P.consumer_contract_bindings){
  const r=P.rebound_contracts.find(r=>r.consumer_module===b.consumer&&r.contract_index===b.contract_index&&r.qualified_name===b.qualified_name);
  ck("Complete additive binding "+b.consumer+"/"+b.contract_index,!!r&&eq(b.consumer_API,r.retained_consumer_API)&&eq(b.historical_contract,r.historical_contract)&&eq(b.selected_contract,r.current_contract)&&eq(b.current_owner,r.current_owner)&&b.full_source_header_literal===r.header_literal&&b.whole_declaration_literal===r.body_literal&&b.primary_consumer_API_unchanged===true);
  if(!b.whole_declaration_literal)ck("Changed body exact measured inverse "+b.qualified_name,P.repair_lineage.some(l=>l.module===r.current_owner.module&&eq(l.source_inverse,b.source_inverse)));
 }
 ck("Every rebound has an additive consumer row",P.consumer_contract_bindings.length===8);
 for(const it of P.repair_interfaces){
  const line=P.repair_lineage.find(l=>l.module===it.module),before=sources.get(it.before.git_blob),after=sources.get(it.after.git_blob),v=JSON.parse(I.repair_inverses.find(w=>eq(w.pin,it.source_inverse)).raw);
  ck("Repair interface exact closed tuple "+it.module,!!line&&eq(it.before,line.original_source)&&eq(it.after,line.source)&&eq(it.driver,line.driver)&&eq(it.current_API,line.API)&&eq(it.current_full_peer,line.full_peer));
  ck("Complete repair inverse bound "+it.module,eq(v.before,it.before)&&eq(v.after,it.after)&&v.full_before_utf8===before.raw&&v.full_after_utf8===after.raw&&eq(v.driver_before,it.driver)&&eq(v.driver_after,it.driver));
  ck("Every repair header retained "+it.module,it.all_headers_literal===true&&it.rows.every(r=>r.full_header_literal===true&&r.before.full_header===r.after.full_header));
  for(const r of it.rows){
   ck("Repair before exact whole declaration "+it.module+"/"+r.name,before.raw.slice(r.before.source_start_utf16,r.before.source_end_utf16)===r.before.full_declaration);
   ck("Repair after exact whole declaration "+it.module+"/"+r.name,after.raw.slice(r.after.source_start_utf16,r.after.source_end_utf16)===r.after.full_declaration);
   ck("Repair body-literal flag exact "+it.module+"/"+r.name,r.whole_declaration_literal===(r.before.full_declaration===r.after.full_declaration));
  }
 }
 ck("Exact six plus five repair declarations",eq(P.repair_interfaces.map(r=>r.rows.length),[6,5]));
 for(const s of B.subjects){
  const f=F.build_order[s.index],t=B.targets[s.index],reachable=new Set();
  const visit=m=>{if(reachable.has(m))return;const r=moduleOwners.get(m);if(!r)throw Error("Missing project owner "+m);reachable.add(m);for(const a of r.imports)if(moduleOwners.has(a))visit(a);};
  visit(s.module);
  ck("Complete current subject tuple "+s.index,s.module===f.module&&eq(s.source,f.source)&&eq(s.driver,f.public_type_audit.source)&&eq(s.API,f.api)&&eq(s.primary_API,f.api)&&eq(s.peer,f.peer)&&s.peer_status===f.peer_status&&s.own_status==="SOURCE_ONLY_UNCOMPILED");
  ck("Exact effective transitive module set "+s.index,eq([...reachable].sort(),[...t.effective_closure_modules].sort()));
  ck("Complete qualified pending own partition "+s.index,eq([...reachable].sort(),[s.module,...s.qualified.map(q=>q.module),...s.pending.map(q=>q.module)].sort()));
  for(const q of s.qualified){const r=pool.providers[q.qualification.provider_index];ck("Whole qualified scope "+s.index+"/"+q.module,!!r&&eq(q.record,r)&&q.module===r.module&&eq(q.source,r.source)&&eq(q.object,r.object)&&q.qualification.status==="QUALIFIED_ACTUAL229"&&eq(q.qualification.authority,D.providers.pin)&&eq(q.qualification.path,["providers",q.qualification.provider_index]));}
  for(const q of s.pending){const p=F.build_order[q.selected_index];ck("Whole selected pending scope "+s.index+"/"+q.module,!!p&&q.selected_index<s.index&&q.module===p.module&&eq(q.source,p.source)&&eq(q.driver,p.public_type_audit.source)&&eq(q.API,p.api)&&eq(q.primary_API,p.api)&&eq(q.peer,p.peer)&&q.status==="REVIEWED_PENDING_NATIVE_SAME_SELECTION"&&q.peer_status===p.peer_status);}
 }
 const edges=[],std=[];
 for(const [name,r]of moduleOwners)for(const parent of r.imports){if(moduleOwners.has(parent))edges.push({from:name,to:parent,kind:"PROJECT_IMPORT",source:moduleOwners.get(parent).source});else std.push({from:name,to:parent,kind:"STANDARD_LIBRARY_IMPORT"});}
 const sortEdges=a=>[...a].sort((x,y)=>(x.from+"|"+x.to).localeCompare(y.from+"|"+y.to));
 ck("Every exact project import edge retained",edges.length===86&&eq(sortEdges(edges),sortEdges(B.project_edges)));
 ck("Every exact standard import edge retained",std.length===2&&eq(sortEdges(std),sortEdges(B.standard_edges)));
 ck("Exact current reference counts",B.subjects.reduce((n,s)=>n+s.qualified.length,0)===345&&B.subjects.reduce((n,s)=>n+s.pending.length,0)===16);
 ck("Current metadata-only qualification preserves all ten primary snapshots",B.subjects.every(s=>s.primary_API_and_closure_unchanged===true)&&B.targets.every(s=>s.frozen_API_retained===true&&s.source_and_driver_retained===true));
 ck("No source native or ref invocation",B.source_compiler_invocations===0&&B.imported_driver_invocations===0&&B.native_invocations===0&&B.ref_mutations===0);
 return {schema:"FRONTIER_NATIVE47_REPAIRED_PARENT_DISTINCT_CHECKS_V1",comparisons:checks.length,checks,findings,counts:{contracts:171,headers_literal:171,whole_bodies_literal:169,reviewed_changed_used_bodies:2,owner_rebindings:8,repair_declarations:11,qualified_references:345,selected_pending_references:16},execution:{pure_metadata_checks:1,source_proof_review:0,validator:0,controller:0,native:0,compiler:0,observer:0,adopter:0,original_endpoints:0}};
}