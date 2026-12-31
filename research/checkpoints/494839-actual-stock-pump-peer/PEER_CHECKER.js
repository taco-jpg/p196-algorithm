function verifyPump(I,H){
 const checks=[...I.coreChecks.checks],chk=(id,pass)=>checks.push({id,pass:!!pass}),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const a=I.api,c=I.closure,by=new Map(c.nodes.map(x=>[x.module,x])),pool=[...I.poolCache.restored_rows,...I.guard16.accepted,...I.guard17.accepted];
 chk("api_source_full",a.subject.source_text===I.source&&pinEq(H.textPin(I.source),a.subject.source));
 chk("api_driver_full",a.driver.source_text===I.driver&&pinEq(H.textPin(I.driver),a.driver.source));
 chk("whole_closure_pin",pinEq(a.complete_source_closure,I.pins.closure));
 chk("current_guard17_pin",pinEq(a.current_authority,I.pins.guard17));
 chk("literal_source_imports",H.equal(a.subject.imports,["P196.OriginalArithmeticGuard.AcceptedStockCut"]));
 const own=a.own_declarations,publicRows=own.filter(x=>x.visibility==="public");
 chk("four_own_three_public",own.length===4&&publicRows.length===3&&H.equal(publicRows,a.public_types));
 for(const d of [...own,...a.direct_defining_contracts]){
  const prefix=(d.module===a.subject.module?"own/":"direct/")+d.qualified_name,n=by.get(d.module);
  chk(prefix+"/module_source",!!n&&pinEq(n.source,d.source));
  chk(prefix+"/exact_extent",!!n&&n.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  chk(prefix+"/literal_header",d.full_declaration.startsWith(d.full_header));
  chk(prefix+"/header_identity",pinEq(H.textPin(d.full_header),d.header_identity));
  chk(prefix+"/declaration_identity",pinEq(H.textPin(d.full_declaration),d.declaration_identity));
  const ft=d.binders?"∀ "+d.binders+",\n  "+d.return_type:d.return_type;
  chk(prefix+"/complete_type_components",d.full_type===ft||d.kind==="structure"&&d.full_type==="∀ "+d.binders+", "+d.return_type);
 }
 chk("direct_contract_count",a.direct_defining_contracts.length===32);
 const prior=new Map(I.stockDirect.map(x=>[x.qualified_name,x]));
 for(const d of a.direct_defining_contracts){const old=prior.get(d.qualified_name);if(old)chk(d.qualified_name+"/inherited_literal_contract",["full_header","full_type","full_declaration"].every(k=>d[k]===old[k]));}
 const fin=a.direct_defining_contracts.find(d=>d.name==="fin_injective_le");
 chk("accepted_finite_cardinality_contract",fin.full_type==="∀ (k N : Nat) (f : Fin k → Fin N)\n    (hi : ∀ i j, f i = f j → i = j),\n  k ≤ N");
 const auditNames=[...I.source.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>"P196.OriginalArithmeticGuard.ActualStockPump."+m[1]);
 chk("api_audit_order",H.equal(a.ordered_audits,auditNames)&&H.equal(a.driver.ordered_audits,auditNames));
 chk("private_helper_not_audited",!a.ordered_audits.some(x=>x.endsWith("cut_loop_multiples")));
 const ex=[...I.driver.matchAll(/^example\b/gm)].map(m=>I.driver.slice(m.index,I.driver.indexOf(":= by",m.index)).trimEnd());
 for(let k=0;k<publicRows.length;k++)chk(publicRows[k].name+"/source_to_driver_complete_header",ex[k]===publicRows[k].full_header.replace(/^theorem [A-Za-z0-9_]+/,"example"));
 const expectedEdges=[];let actual=0,pending=0;
 for(const n of c.nodes){
  chk(n.module+"/whole_source_hash",pinEq(H.textPin(n.source_text),n.source));
  const imports=[...n.source_text.matchAll(/^import ([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  chk(n.module+"/literal_imports",H.equal(imports,n.imports));
  for(const d of imports)expectedEdges.push({from:n.module,to:d,kind:d.startsWith("P196.")?"project":"sdk"});
  if(n.module===a.subject.module){chk(n.module+"/own_uncompiled",n.status==="OWN_SOURCE_ONLY_UNCOMPILED"&&n.object==null);continue;}
  if(n.module==="P196.OriginalArithmeticGuard.AcceptedStockCut"){pending++;chk(n.module+"/pending_literal_parent",n.source.git_blob==="b159cdc3a73aef9feedff5ae325d37e91f0d8e04"&&n.object==null&&n.status==="PENDING_EXACT_SUBJECT_PROVIDER");continue;}
  actual++;const rows=pool.filter(p=>p.module===n.module&&pinEq(p.source,n.source)&&pinEq(p.object,n.object));
  chk(n.module+"/exact_actual_provider",rows.length===1&&n.status==="ACTUAL_QUALIFIED_PROVIDER");
  chk(n.module+"/literal_authority_row",rows.length===1&&H.equal(rows[0],n.authority.row));
 }
 chk("nineteen_source_graph",c.nodes.length===19&&by.size===19&&actual===17&&pending===1);
 chk("literal_all_edges",H.equal(expectedEdges,c.edges));
 const seen=new Set(),gray=new Set(),topo=[];let cycle=false,missing=[];
 function walk(m){if(seen.has(m))return;if(gray.has(m)){cycle=true;return;}const n=by.get(m);if(!n){missing.push(m);return;}gray.add(m);for(const d of n.imports)if(d.startsWith("P196."))walk(d);gray.delete(m);seen.add(m);topo.push(m);}
 walk(a.subject.module);chk("reachable_acyclic_full_closure",seen.size===19&&!cycle&&missing.length===0);chk("topology_order_literal",H.equal(topo,c.order));
 chk("project_sdk_edge_counts",expectedEdges.filter(e=>e.kind==="project").length===22&&expectedEdges.filter(e=>e.kind==="sdk").length===1);
 chk("exact_source_history_pins",pinEq(a.source_history.initial,I.pins.initial)&&pinEq(a.source_history.one_site_inverse,I.pins.inverse));
 chk("parent_peer_current_subject",I.stockPeerIndex.source.git_blob==="b159cdc3a73aef9feedff5ae325d37e91f0d8e04"&&I.stockPeerIndex.driver.git_blob==="7e46a2839d140e6d7085580aa3b132b0acde2fa5"&&I.stockPeerReview.status==="CLOSED_NO_SOURCE_DRIVER_OR_API_AMENDMENT");
 chk("current_parent_peer_does_not_admit_source",I.stockPeerQualification.subject.git_blob==="b159cdc3a73aef9feedff5ae325d37e91f0d8e04"&&I.stockPeerQualification.counts.own_uncompiled===1&&I.stockPeerQualification.execution.source===0);
 for(const row of I.authorReadbacks)chk("author_readback/"+row.path,row.whole_readback===true);
 return {schema:"P196_ACTUAL_STOCK_PUMP_DISTINCT_PEER_CHECKS_V1",source:I.pins.source,driver:I.pins.driver,api:I.pins.api,closure:I.pins.closure,checks,counts:{comparisons:checks.length,failures:checks.filter(x=>!x.pass).length,own_declarations:4,public_types:3,audits:3,direct_contracts:32,whole_sources:19,actual_providers:17,pending_external:1,own_uncompiled:1,project_edges:22,sdk_edges:1},failures:checks.filter(x=>!x.pass),execution:{source:0,driver:0,provider:0,compiler:0,native_certificate:0,original_endpoints:0}};
}