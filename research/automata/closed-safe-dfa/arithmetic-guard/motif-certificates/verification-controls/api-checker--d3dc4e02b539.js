function reviewMotifPrefixAPI(d,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v});
 for(const [name,w] of Object.entries(d.documents))eq("whole immutable "+name,H.textPin(w.raw),w.pin);
 const w=d.documents,a=w.API.data,g=w.closure.data,c=w.contracts.data,s=w.SDK.data,decls=w.decls.data,t=w.types.data,donor=w.donor.data,add=w.addition.data;
 const source=w.source.raw,driver=w.driver.raw,providers=d.baseline.data.providers;
 eq("subject module",a.subject.module,"P196.OriginalMotifPrefixCycle");
 eq("whole source binding",[a.subject.source,a.subject.full_source_utf8],[w.source.pin,source]);
 eq("whole driver binding",[a.subject.driver,a.subject.full_driver_utf8],[w.driver.pin,driver]);
 eq("declarations pointer",a.complete_declarations.document,w.decls.pin);
 eq("type packet pointer",a.full_type_packet,w.types.pin);
 eq("contract pointer",a.used_defining_contracts.document,w.contracts.pin);
 eq("SDK pointer",a.standard_library_contracts.document,w.SDK.pin);
 eq("closure pointer",a.dependency_closure,w.closure.pin);
 eq("whole addition pointer",a.whole_addition,w.addition.pin);
 eq("donor pointer",a.donor_reuse,w.donor.pin);
 eq("all own declarations",a.own_declarations,decls.declarations);
 eq("all full types",a.public_types,t.types);
 eq("type packet source and driver",[t.source,t.driver,t.full_driver_utf8],[w.source.pin,w.driver.pin,driver]);
 eq("complete driver copy",[a.complete_public_type_driver.source,a.complete_public_type_driver.full_driver_utf8],[w.driver.pin,driver]);
 eq("declaration count",decls.declarations.length,12);
 eq("private declaration count",decls.declarations.filter(r=>r.private).length,4);
 for(const r of decls.declarations){
  eq("own source "+r.name,r.source,w.source.pin);
  eq("own declaration span "+r.name,source.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  ok("own header complete prefix "+r.name,r.full_declaration.startsWith(r.full_header));
  eq("own header identity "+r.name,H.textPin(r.full_header),r.header_identity);
  eq("own declaration identity "+r.name,H.textPin(r.full_declaration),r.declaration_identity);
 }
 eq("twelve full public types",t.types.length,12);
 const expectedNames=["MotifDynamics","MotifDynamics.mk","MotifDynamics.frame","MotifDynamics.next","MotifDynamics.edge","certificateDynamics","certificateState","frame_prefix_stable","certificate_iterPairs_frame","certificate_return_initial_columns","supplied_motif_no_six_return","motif_certificate_no_six_frame_return"].map(n=>"P196.OriginalMotifPrefixCycle."+n);
 eq("complete type order",t.types.map(r=>r.qualified_name),expectedNames);
 for(const r of t.types){
  const owner=decls.declarations.find(x=>x.name===r.source_declaration_name);
  ok("type source owner "+r.qualified_name,!!owner&&!owner.private);
  eq("type source/header/whole "+r.qualified_name,[r.source,r.full_header,r.full_declaration],[w.source.pin,owner.full_header,owner.full_declaration]);
  eq("type source extent "+r.qualified_name,source.slice(r.source_declaration_start_utf16,r.source_declaration_end_utf16),owner.full_declaration);
  eq("full driver extent "+r.qualified_name,driver.slice(r.driver_start_utf16,r.driver_end_utf16),r.full_imported_example);
  eq("full driver identity "+r.qualified_name,[r.driver,H.textPin(r.full_imported_example)],[w.driver.pin,r.example_identity]);
  ok("exact supplied target in example "+r.qualified_name,r.full_imported_example.includes(r.qualified_name));
  ok("complete imported type "+r.qualified_name,r.full_imported_example.startsWith("example : "+r.complete_imported_type+" :="));
 }
 const audits=[...driver.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 eq("five full ordered audits",audits,expectedNames.slice(-5));
 eq("API ordered audits",a.ordered_axiom_audits,audits);eq("type ordered audits",t.ordered_axiom_audits,audits);
 eq("complete source audits",[...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>"P196.OriginalMotifPrefixCycle."+m[1]),audits);
 eq("current authority exact",[a.current_authority.actual109,a.current_authority.current1010,a.current_authority.adoption],[d.baseline.pin,d.ledger.pin,d.adoption.pin]);
 eq("graph same authority",g.current_authority,a.current_authority);
 ok("own source unconsumed",!d.ledger.data.excluded_source_ids.includes(w.source.pin.git_blob));
 eq("graph node count",g.nodes.length,19);eq("graph exact expected sources",g.nodes.map(r=>[r.module,r.source]),d.expected_graph.map(r=>[r.module,r.source]));
 const nodes=new Map(g.nodes.map(r=>[r.module,r])),edges=[],standard=[];
 for(const n of g.nodes){
  eq("graph whole source "+n.module,H.textPin(n.full_source_utf8),n.source);
  const imports=[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  eq("literal module imports "+n.module,n.imports,imports);
  for(const m of imports)(nodes.has(m)?edges:standard).push({importer:n.module,imported:m});
  const prior=providers.find(r=>r.module===n.module);
  if(prior){
   eq("qualified source/object "+n.module,[n.source,n.object],[prior.source,prior.object]);
   eq("qualified scope "+n.module,n.status,"QUALIFIED_CURRENT109_EXACT_SOURCE_AND_OBJECT");
   eq("qualified locator document "+n.module,n.qualification.document,d.baseline.pin);
   eq("qualified locator row "+n.module,n.qualification.path,["providers",providers.indexOf(prior)]);
   eq("qualified entire scope row "+n.module,n.qualification.row,prior);
  }else if(n.module===a.subject.module){
   eq("own source-only status/object "+n.module,[n.status,n.object],["OWN_SOURCE_ONLY_NATIVE_UNINVOKED",null]);
  }else{
   eq("pending native6 status/object "+n.module,[n.status,n.object],["SOURCE_PEER_CLOSED_NATIVE6_RESULT_PENDING",null]);
   eq("pending closure document "+n.module,n.qualification.historical_parent_closure,d.noSixClosure.pin);
   const path=n.qualification.historical_node_path;ok("valid pending locator "+n.module,Array.isArray(path)&&path[0]==="nodes"&&Number.isInteger(path[1])&&path[1]>=0);
   const old=d.noSixClosure.data.nodes[path[1]];
   eq("pending exact inherited source "+n.module,[old.module,old.source],[n.module,n.source]);
  }
 }
 const sort=e=>e.map(x=>x.importer+" -> "+x.imported).sort();
 eq("exact project edge set",sort(g.edges),sort(edges));eq("exact SDK edge set",sort(g.standard_edges),sort(standard));
 eq("topological module order",g.topological_order,g.nodes.map(r=>r.module));
 ok("all project imports earlier",edges.every(e=>g.topological_order.indexOf(e.imported)<g.topological_order.indexOf(e.importer)));
 eq("closed graph count partition",[g.nodes.filter(n=>n.status==="QUALIFIED_CURRENT109_EXACT_SOURCE_AND_OBJECT").length,g.nodes.filter(n=>n.status==="SOURCE_PEER_CLOSED_NATIVE6_RESULT_PENDING").length,g.nodes.filter(n=>n.status==="OWN_SOURCE_ONLY_NATIVE_UNINVOKED").length],[13,5,1]);
 eq("project contract and supplier counts",[c.contracts.length,c.whole_suppliers.length],[23,8]);
 for(const whole of c.whole_suppliers){
  eq("contract whole source "+whole.module,H.textPin(whole.full_source_utf8),whole.source);
  eq("contract whole graph owner "+whole.module,whole.source,nodes.get(whole.module).source);
 }
 for(const r of c.contracts){
  const whole=c.whole_suppliers.find(x=>x.module===r.module);
  eq("contract exact source "+r.qualified_name,r.source,whole.source);
  eq("contract full span "+r.qualified_name,whole.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq("contract header/full digests "+r.qualified_name,[H.textPin(r.full_header),H.textPin(r.full_declaration)],[r.header_identity,r.declaration_identity]);
  ok("contract complete header prefix "+r.qualified_name,r.full_declaration.startsWith(r.full_header));
  eq("contract current qualification "+r.qualified_name,r.current_qualification,nodes.get(r.module).qualification);
 }
 eq("exact SDK row count",s.contracts.length,11);eq("SDK whole source count",s.whole_sources.length,5);
 for(const whole of s.whole_sources)eq("SDK complete source "+whole.module,H.textPin(whole.full_source_utf8),whole.source);
 for(const r of s.contracts){
  const whole=s.whole_sources.find(x=>x.source.git_blob===r.source.git_blob);
  ok("SDK whole owner present "+r.qualified_name,!!whole);
  eq("SDK complete declaration span "+r.qualified_name,whole.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq("SDK header/full digests "+r.qualified_name,[H.textPin(r.full_header),H.textPin(r.full_declaration)],[r.header_identity,r.declaration_identity]);
  ok("SDK complete header prefix "+r.qualified_name,r.full_declaration.startsWith(r.full_header));
 }
 eq("literal private donor declaration",donor.literal_private_adapter.donor_record.full_declaration,donor.literal_private_adapter.local_record.full_declaration);
 eq("private donor local owner",donor.literal_private_adapter.local_record,decls.declarations.find(r=>r.name==="motifPower_add"));
 eq("whole addition current source",add.source_after_utf8,source);eq("whole addition current driver",add.driver_after_utf8,driver);
 eq("whole addition source inverse",add.source_inverse,[{start_utf16:0,before:source,after:""}]);eq("whole addition driver inverse",add.driver_inverse,[{start_utf16:0,before:driver,after:""}]);
 eq("whole addition blank bases",[add.source_before_utf8,add.driver_before_utf8],["",""]);
 eq("source generalization inverse",a.history.minimal_carrier_inverse,d.sourceInverse.pin);
 eq("complete constructor driver inverse",a.history.generated_type_audits,d.driverInverse.pin);
 eq("exact parent source modules",a.parents.map(r=>r.module),["P196.OriginalMotifCertificate","P196.CarrySwitchOriginalSixPrefixObstruction"]);
 eq("NoSix parent source/API/peer",[a.parents[1].source,a.parents[1].API,a.parents[1].peer.git_blob],[d.noSixAPI.data.subject.source,d.noSixAPI.pin,"f3b80dc7f508c2c236a237009689ea930b2ca8e6"]);
 eq("NoSix object remains absent",a.parents[1].object,null);
 eq("no native/provider/ref execution",[a.native_invocations,a.source_compiler_invocations,a.imported_driver_invocations,a.original_endpoint_requests,a.ref_mutations],[0,0,0,0,0]);
 return{schema:"P196_MOTIF_PREFIX_CYCLE_INDEPENDENT_API_CHECKS_V1",status:checks.every(r=>r.pass)?"API_FULL_TYPES_CONTRACTS_CURRENT_CLOSURE_CLOSED":"API_FINDING",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,native_invocations:0,enumerations:0,original_endpoint_requests:0,ref_actions:0};
}