function reviewMotifPositiveReturn(d,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v});
 const w=d.documents,a=w.API.data,g=w.closure.data,c=w.contracts.data,s=w.SDK.data,ds=w.decls.data,t=w.types.data,q=w.qualification.data,re=w.reuse.data,iv=w.inverse.data;
 const source=w.source.raw,driver=w.driver.raw,providers=d.providers.data.providers;
 for(const [name,x] of Object.entries(w))eq("whole immutable "+name,H.textPin(x.raw),x.pin);
 for(const [name,x] of Object.entries(d.authority))eq("whole authority "+name,H.textPin(x.raw),x.pin);
 const authority={qualified116:d.providers.pin,native6_adoption:d.adoption.pin,current1017:d.ledger.pin,root_ratification:d.ratification.pin};
 eq("subject module",a.subject.module,"P196.OriginalMotifPositiveReturn");
 eq("source and driver identity",[a.subject.source,a.subject.driver],[w.source.pin,w.driver.pin]);
 eq("whole source copies",[a.whole_source_utf8,ds.whole_source_utf8],[source,source]);
 eq("complete driver copies",[a.complete_public_type_driver.source,a.complete_public_type_driver.whole_utf8,t.driver,t.whole_driver_utf8],[w.driver.pin,driver,w.driver.pin,driver]);
 eq("declaration pointer",a.declaration_document,w.decls.pin);eq("types pointer",a.public_type_document,w.types.pin);
 eq("contract pointer",a.contract_document,w.contracts.pin);eq("SDK pointer",a.standard_library_reuse.document,w.SDK.pin);
 eq("closure pointer",a.complete_source_closure,w.closure.pin);eq("qualification pointer",a.current_qualification,w.qualification.pin);
 eq("inverse pointer",a.whole_addition_inverse,w.inverse.pin);eq("reuse pointer",a.literal_accepted_reuse,w.reuse.pin);
 eq("API literal declarations",a.own_declarations,ds.declarations);eq("API literal public types",a.public_types,t.types);
 eq("API literal contracts",a.direct_defining_contracts,c.contracts);eq("API complete SDK count/document",[a.standard_library_reuse.contracts,a.standard_library_reuse.whole_sources,a.standard_library_reuse.document],[s.contracts.length,s.whole_sources.length,w.SDK.pin]);
 eq("declaration names",ds.declarations.map(x=>x.name),["iterPairs_lower_potential","folded_width","folded_head","motifPower_nil","empty_frame_word","positive_frame_return_nonempty","motif_dynamics_no_six_frame_return"]);
 eq("private/public count",[ds.declarations.filter(x=>x.private).length,ds.declarations.filter(x=>!x.private).length],[4,3]);
 for(const r of ds.declarations){
  eq("own source "+r.name,r.source,w.source.pin);
  eq("own full span "+r.name,source.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq("own byte start "+r.name,H.utf8(source.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  eq("own byte end "+r.name,H.utf8(source.slice(0,r.source_end_utf16)).length,r.source_end_byte);
  ok("own header prefix "+r.name,r.full_declaration.startsWith(r.full_header));
  eq("own header/full digests "+r.name,[H.textPin(r.full_header),H.textPin(r.full_declaration)],[r.header_identity,r.declaration_identity]);
 }
 const names=ds.declarations.filter(x=>!x.private).map(x=>x.qualified_name);
 eq("three complete types",t.types.length,3);eq("exact public order",a.public_type_order,names);
 eq("exact type order",t.types.map(x=>x.qualified_name),names);
 for(const r of t.types){
  const owner=ds.declarations.find(x=>x.name===r.source_declaration_name);
  ok("public owner "+r.name,owner&&!owner.private);
  eq("type declaration/header "+r.name,[r.full_header,r.full_declaration],[owner.full_header,owner.full_declaration]);
  eq("type exact source span "+r.name,source.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq("type source/digests "+r.name,[r.source,r.header_identity,r.declaration_identity],[w.source.pin,owner.header_identity,owner.declaration_identity]);
  eq("type example aliases "+r.name,r.full_example,r.full_imported_example);
  eq("complete example span "+r.name,driver.slice(r.driver_start_utf16,r.driver_end_utf16),r.full_imported_example);
  eq("complete example digest "+r.name,H.textPin(r.full_imported_example),r.example_identity);
  eq("complete example driver "+r.name,r.driver,w.driver.pin);
  eq("full quantified example "+r.name,r.full_example,"example : "+r.full_type+" :=\n  @"+r.qualified_name);
 }
 const audits=[...driver.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 eq("three exact audits",audits,names);eq("type audits",t.ordered_audits,audits);eq("API audits",a.ordered_audits,audits);
 eq("driver audit contract",a.complete_public_type_driver.ordered_audits,audits);
 eq("source audit contract",[...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:a.subject.namespace+"."+x[1]),audits);
 eq("all current authority",a.current_authority,authority);eq("closure authority",g.current_authority,authority);eq("qualification authority",q.current_authority,authority);
 eq("actual116 provider count",providers.length,116);eq("actual116 byte sum",providers.reduce((n,r)=>n+r.object.bytes,0),66441208);
 eq("current exclusion count",d.ledger.data.excluded_source_ids.length,1017);ok("fresh own source",!d.ledger.data.excluded_source_ids.includes(w.source.pin.git_blob));
 eq("graph node count",g.nodes.length,20);
 const nodes=new Map(g.nodes.map(n=>[n.module,n])),edges=[],standard=[];
 for(const n of g.nodes){
  eq("graph complete source "+n.module,H.textPin(n.full_source_utf8),n.source);
  const imports=[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  eq("graph literal imports "+n.module,n.imports,imports);
  for(const m of imports)(nodes.has(m)?edges:standard).push({importer:n.module,imported:m});
  const p=providers.find(x=>x.module===n.module);
  if(p){
   eq("qualified exact source/object "+n.module,[n.source,n.object],[p.source,p.object]);
   eq("qualified status "+n.module,n.status,"QUALIFIED_CURRENT116_EXACT_SOURCE_AND_OBJECT");
   eq("qualified locator "+n.module,[n.qualification.document,n.qualification.path],[d.providers.pin,["providers",providers.indexOf(p)]]);
   eq("qualified whole row "+n.module,n.qualification.row,p);
  }else if(n.module===a.subject.module){
   eq("own pending status/object "+n.module,[n.status,n.object],["OWN_SOURCE_ONLY_NATIVE_UNINVOKED",null]);eq("own whole source "+n.module,n.full_source_utf8,source);
  }else{
   eq("sole pending parent source "+n.module,[n.module,n.source],[d.prefixAPI.data.subject.module,d.prefixSource.pin]);
   eq("pending parent status/object "+n.module,[n.status,n.object],["SOURCE_AND_TYPE_PEER_CLOSED_NATIVE_PENDING",null]);
   eq("pending parent API/peer "+n.module,[n.qualification.API,n.qualification.peer],[d.prefixAPI.pin,d.prefixPeer.pin]);
   const path=n.qualification.historical_node_path;
   ok("historical parent path valid "+n.module,Array.isArray(path)&&path[0]==="nodes"&&Number.isInteger(path[1])&&path[1]>=0);
   eq("historical parent closure "+n.module,n.qualification.historical_parent_closure,d.prefixClosure.pin);
   eq("historical parent source "+n.module,d.prefixClosure.data.nodes[path[1]].source,n.source);
  }
 }
 const sort=es=>es.map(x=>x.importer+" -> "+x.imported).sort();
 eq("project exact edges",sort(g.edges),sort(edges));eq("SDK exact edges",sort(g.standard_edges),sort(standard));
 eq("topological order",g.topological_order,g.nodes.map(x=>x.module));
 ok("imports precede consumers",edges.every(e=>g.topological_order.indexOf(e.imported)<g.topological_order.indexOf(e.importer)));
 eq("current partition counts",[g.nodes.filter(n=>n.status==="QUALIFIED_CURRENT116_EXACT_SOURCE_AND_OBJECT").length,g.nodes.filter(n=>n.status==="SOURCE_AND_TYPE_PEER_CLOSED_NATIVE_PENDING").length,g.nodes.filter(n=>n.status==="OWN_SOURCE_ONLY_NATIVE_UNINVOKED").length],[18,1,1]);
 eq("contract/supplier counts",[c.contracts.length,c.whole_suppliers.length],[31,9]);
 for(const [i,x] of c.whole_suppliers.entries()){
  eq("supplier whole source "+x.module,H.textPin(x.full_source_utf8),x.source);eq("supplier graph owner "+x.module,x.source,nodes.get(x.module).source);
  eq("API supplier locator "+x.module,a.whole_supplier_sources[i],{module:x.module,source:x.source,whole_document:w.contracts.pin,path:["whole_suppliers",i]});
 }
 for(const r of c.contracts){
  const owner=c.whole_suppliers.find(x=>x.module===r.module);
  eq("contract source "+r.qualified_name,r.source,owner.source);
  eq("contract complete extent "+r.qualified_name,owner.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  ok("contract complete header prefix "+r.qualified_name,r.full_declaration.startsWith(r.full_header));
  eq("contract header/whole digests "+r.qualified_name,[H.textPin(r.full_header),H.textPin(r.full_declaration)],[r.header_identity,r.declaration_identity]);
  const p=providers.find(x=>x.module===r.module);
  if(p){
   eq("contract current source via qualified116 "+r.qualified_name,r.source,p.source);
   const h=r.current_qualification;
   if(h.document){
    eq("historical contract authority "+r.qualified_name,h.document,d.historicalProviders.pin);
    const old=d.historicalProviders.data.providers[h.path[1]];
    eq("historical contract complete row "+r.qualified_name,h.row,old);
    eq("historical/current unchanged source-object "+r.qualified_name,[old.module,old.source,old.object],[p.module,p.source,p.object]);
   }else{
    eq("historical pending closure "+r.qualified_name,h.historical_parent_closure,d.historicalNoSixClosure.pin);
    const old=d.historicalNoSixClosure.data.nodes[h.historical_node_path[1]];
    eq("historical pending/current admitted source "+r.qualified_name,[old.module,old.source],[p.module,p.source]);
    eq("pending snapshot object "+r.qualified_name,h.object,null);
   }
  }
  else eq("pending contract qualification "+r.qualified_name,r.current_qualification,nodes.get(r.module).qualification);
 }
 eq("SDK counts",[s.contracts.length,s.whole_sources.length],[15,6]);
 for(const x of s.whole_sources)eq("SDK full source "+x.module,H.textPin(x.full_source_utf8),x.source);
 for(const r of s.contracts){
  const x=s.whole_sources.find(x=>x.source.git_blob===r.source.git_blob);
  ok("SDK owner exists "+r.qualified_name,!!x);
  eq("SDK complete declaration "+r.qualified_name,x.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  ok("SDK header prefix "+r.qualified_name,r.full_declaration.startsWith(r.full_header));
  eq("SDK complete header/whole pins "+r.qualified_name,[H.textPin(r.full_header),H.textPin(r.full_declaration)],[r.header_identity,r.declaration_identity]);
 }
 eq("retained contract snapshot qualification",q.contract_snapshot_qualification,"The immutable full contract packet preserves its earlier provider qualification. Current module/source/object ownership is the current116 closure and exact_provider_bindings here; no declaration, proof, source extent or parent API changes.");
 eq("first109 exact prior qualification rows",providers.slice(0,109),d.historicalProviders.data.providers);
 eq("qualified binding count",q.exact_provider_bindings.length,18);
 for(const r of q.exact_provider_bindings){
  const p=providers[r.current_provider_index];
  eq("qualification exact binding "+r.module,[p.module,p.source,p.object],[r.module,r.source,r.current_object]);
  eq("qualified node source/object "+r.module,[nodes.get(r.module).source,nodes.get(r.module).object],[p.source,p.object]);
 }
 eq("parent count",a.current_parent_bindings.length,1);
 const parent=a.current_parent_bindings[0];
 eq("parent source/driver/API/peer",[parent.source,parent.driver,parent.API,parent.peer],[d.prefixSource.pin,d.prefixDriver.pin,d.prefixAPI.pin,d.prefixPeer.pin]);
 eq("parent stable peer locators",[parent.source_path,parent.driver_path,parent.API_path],[["subject","source"],["subject","driver"],["subject","API"]]);
 eq("parent closed peer identity",[d.prefixPeer.data.subject.source,d.prefixPeer.data.subject.driver,d.prefixPeer.data.subject.API],[parent.source,parent.driver,parent.API]);
 eq("parent remains native-pending",parent.compiled,false);
 eq("whole new source forward",iv.complete_forward.source_utf8,source);eq("whole new driver forward",iv.complete_forward.driver_utf8,driver);
 eq("whole addition before",iv.before,{source:null,driver:null});eq("whole addition after",iv.after,{source:w.source.pin,driver:w.driver.pin});
 eq("whole inverse exact",iv.complete_inverse,{operation:"remove_only_added_source_and_driver",source:null,driver:null});
 eq("donor source",re.source,w.source.pin);
 for(const r of re.donors){
  const owner=c.whole_suppliers.find(x=>x.module===r.module);
  eq("literal accepted donor "+r.qualified_name,owner.full_source_utf8.slice(r.donor_source_start_utf16,r.donor_source_end_utf16),r.complete_literal_span);
  eq("literal local reuse "+r.qualified_name,source.slice(r.new_source_start_utf16,r.new_source_end_utf16),r.complete_literal_span);
  eq("literal reuse digest "+r.qualified_name,H.textPin(r.complete_literal_span),r.span_identity);
 }
 eq("no executions",a.execution,{native_invocations:0,compiler_invocations:0,provider_replays:0,original_endpoint_requests:0,ref_mutations:0});
 return{schema:"P196_MOTIF_POSITIVE_RETURN_INDEPENDENT_API_CHECKS_V1",status:checks.every(x=>x.pass)?"API_FULL_TYPES_CONTRACTS_CURRENT_CLOSURE_CLOSED":"API_FINDING",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,native_invocations:0,kernel_enumerations:0,original_endpoint_requests:0,ref_actions:0};
}