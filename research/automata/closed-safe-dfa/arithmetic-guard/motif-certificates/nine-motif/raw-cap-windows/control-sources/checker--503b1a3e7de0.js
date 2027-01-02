function audit(input, rawByBlob, H) {
 const checks=[],findings=[];
 function eq(label,a,b){const ok=H.equal(a,b);checks.push({label,ok});if(!ok)findings.push({label,actual:a,expected:b});}
 const yes=(n,x)=>eq(n,!!x,true);
 const d={};
 for(const [k,p] of Object.entries(input.documents)){
  const raw=rawByBlob[p.git_blob];yes("present "+k,typeof raw==="string");
  if(typeof raw!=="string")continue;
  eq("hash "+k,H.textPin(raw),p);
  d[k]=(input.raw_documents||[]).includes(k)?raw:JSON.parse(raw);
 }
 const src=d.SOURCE,driver=d.DRIVER,D=d.DECLARATIONS,T=d.TYPES,C=d.CONTRACTS,S=d.SDK,G=d.CLOSURE,Q=d.QUALIFICATION,R=d.REUSE,P=d.SOURCE_PACKET;
 const auditLines=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const pin=input.documents.SOURCE,driverPin=input.documents.DRIVER,subject=D.subject;
 eq("subject module",subject.module,"P196.OriginalMotifNineRawCapWindow");
 eq("subject namespace",subject.namespace,subject.module);eq("subject source",subject.source,pin);eq("subject driver",subject.driver,driverPin);
 eq("declaration count",D.declarations.length,10);eq("private count",D.declarations.filter(x=>x.private).length,8);
 eq("public count",D.declarations.filter(x=>!x.private).length,2);eq("complete source record",D.full_source_utf8,src);
 eq("full type count",T.types.length,2);eq("source audits",auditLines(src),T.ordered_axiom_audits);
 eq("driver audits",auditLines(driver),T.ordered_axiom_audits);eq("public audit order",T.ordered_axiom_audits,D.declarations.filter(x=>!x.private).map(x=>x.qualified_name));
 yes("no forbidden proof tokens",!/\b(sorry|admit|unsafe|axiom|native_decide)\b/.test(src));
 yes("no partial driver checks",!/^#check\b/m.test(driver));eq("single direct source import",imports(src),["P196.OriginalMotifNineCapWindowReset"]);
 eq("single driver import",imports(driver),[subject.module]);eq("complete driver record",T.full_driver_utf8,driver);
 for(const [k,o] of Object.entries({TYPES:T,CONTRACTS:C,QUALIFICATION:Q,REUSE:R,ADDITION:d.ADDITION,WORK:d.WORK})){
  eq(k+" subject",o.subject,subject);
 }
 function row(label,r,raw){
  eq(label+" full slice",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  if(r.source_start_byte!==undefined)eq(label+" start byte",H.utf8(raw.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  if(r.source_end_byte!==undefined)eq(label+" end byte",H.utf8(raw.slice(0,r.source_end_utf16)).length,r.source_end_byte);
  eq(label+" declaration identity",H.textPin(r.full_declaration),r.declaration_identity);
  eq(label+" header identity",H.textPin(r.full_header),r.header_identity);
  yes(label+" complete header prefix",r.full_declaration.startsWith(r.full_header));
 }
 for(const [i,r] of D.declarations.entries()){
  eq("own index "+r.name,r.index,i);eq("own source "+r.name,r.source,pin);row("own "+r.name,r,src);
 }
 for(const [i,t] of T.types.entries()){
  const r=D.declarations.find(x=>x.qualified_name===t.qualified_name);
  yes("type owner "+t.name,!!r&&!r.private);if(!r)continue;
  eq("type index "+t.name,t.index,i);eq("type source "+t.name,t.source,pin);
  eq("full source type "+t.name,t.complete_source_type,r.full_header);
  eq("type source slice "+t.name,src.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
  eq("type source start byte "+t.name,H.utf8(src.slice(0,t.source_start_utf16)).length,t.source_start_byte);
  eq("type source end byte "+t.name,H.utf8(src.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  eq("type full declaration end "+t.name,t.declaration_source_end_utf16,r.source_end_utf16);
  eq("type full declaration byte end "+t.name,t.declaration_source_end_byte,r.source_end_byte);
  eq("imported type identity "+t.name,H.textPin(t.complete_imported_type),t.type_identity);
  eq("example identity "+t.name,H.textPin(t.complete_imported_example),t.example_identity);
  eq("complete driver example "+t.name,driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq("driver start byte "+t.name,H.utf8(driver.slice(0,t.driver_start_utf16)).length,t.driver_start_byte);
  eq("driver end byte "+t.name,H.utf8(driver.slice(0,t.driver_end_utf16)).length,t.driver_end_byte);
  yes("driver complete header "+t.name,t.complete_imported_example.startsWith(t.complete_driver_type_header));
  yes("driver exact target "+t.name,t.complete_imported_example.includes(t.qualified_name));
  eq("audit name "+t.name,t.axiom_audit,t.qualified_name);eq("audit command "+t.name,t.axiom_command,"#print axioms "+t.qualified_name);
  if(t.name==="rawThreeOutput"){
   eq("seven explicit definition arguments",r.full_header,"def rawThreeOutput (g c x q q2 k k2 : Nat) : List Nat");
   eq("complete definition arrow type",t.complete_imported_type,"Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat");
   eq("complete definition driver header",t.complete_driver_type_header,"example : "+t.complete_imported_type);
  }else{
   eq("complete theorem quantified type",t.complete_imported_type,r.full_header.replace(/^theorem \S+\s*/,""));
   eq("complete theorem driver header",t.complete_driver_type_header,r.full_header.replace(/^theorem \S+/,"example"));
  }
 }
 const providers=d.PROVIDERS.providers,authority=G.current_authority;
 eq("provider pool count",providers.length,195);
 eq("authority providers",authority.providers,input.documents.PROVIDERS);eq("authority current",authority.current,input.documents.CURRENT);
 eq("authority adoption",authority.adoption,input.documents.ADOPTION);eq("authority ratification",authority.ratification,input.documents.RATIFICATION);
 eq("qualification authority",Q.current_authority,authority);eq("contracts authority",C.current_authority,authority);
 eq("source packet authority",P.current_authority,authority);eq("provider pool latest adoption",d.PROVIDERS.adoption,input.documents.ADOPTION);
 eq("provider pool current1130",d.PROVIDERS.current1130,input.documents.CURRENT);
 const modules=G.nodes.map(n=>n.module),nodeMap=Object.fromEntries(G.nodes.map(n=>[n.module,n]));
 eq("graph node count",G.nodes.length,48);eq("unique graph modules",new Set(modules).size,48);
 eq("graph order",G.topological_order,modules);eq("graph root",G.root,subject.module);
 eq("graph qualified count",G.nodes.filter(n=>n.status==="ACTUAL_QUALIFIED_PROVIDER").length,45);
 eq("graph pending count",G.nodes.filter(n=>n.pending_owner).length,2);
 eq("graph own count",G.nodes.filter(n=>n.status==="SOURCE_ONLY_UNCOMPILED").length,1);
 function qualification(label,q,module,source,object){
  const j=providers.findIndex(x=>x.module===module);
  yes(label+" module present",j>=0);if(j<0)return;
  const record=q.record||q.complete_original_scope;
  eq(label+" exact module-based index",q.path,["providers",j]);
  eq(label+" authority",q.document||q.authority,input.documents.PROVIDERS);
  eq(label+" complete provider row",record,providers[j]);
  eq(label+" source",source,providers[j].source);
  if(object!==undefined)eq(label+" object",object,providers[j].object);
 }
 const edgeList=[],stdList=[];
 for(const [i,n] of G.nodes.entries()){
  eq("graph index "+n.module,n.index,i);eq("graph source hash "+n.module,H.textPin(n.full_source_utf8),n.source);
  eq("graph literal imports "+n.module,imports(n.full_source_utf8),n.imports);
  for(const p of n.imports){
   (nodeMap[p]?edgeList:stdList).push({from:n.module,to:p});
   if(nodeMap[p])yes("topological dependency "+n.module+" -> "+p,modules.indexOf(p)<i);
  }
  if(n.status==="ACTUAL_QUALIFIED_PROVIDER")qualification("graph qualification "+n.module,n.qualification,n.module,n.source,n.object);
  else if(n.pending_owner){eq("pending source "+n.module,n.source,n.pending_owner.source);eq("pending object absent "+n.module,n.object,null);}
  else{eq("own graph source",n.source,pin);eq("own graph text",n.full_source_utf8,src);eq("own graph object absent",n.object,null);}
 }
 const edgeKey=x=>x.from+"|"+x.to;
 eq("all project edges",G.edges.map(edgeKey).sort(),edgeList.map(edgeKey).sort());
 eq("all SDK boundary edges",G.standard_edges.map(edgeKey).sort(),stdList.map(edgeKey).sort());
 const reachable=new Set();function visit(m){if(reachable.has(m))return;reachable.add(m);for(const p of nodeMap[m].imports)if(nodeMap[p])visit(p);}visit(G.root);
 eq("complete minimal import cone",reachable.size,48);
 eq("qualification exact qualified nodes",Q.qualified_parent_rows.length,45);
 for(const x of Q.qualified_parent_rows){const n=nodeMap[x.module];eq("qualification source "+x.module,x.source,n.source);eq("qualification object "+x.module,x.object,n.object);eq("qualification record "+x.module,x.qualification,n.qualification);}
 eq("pending qualification records",Q.pending_parents,G.nodes.filter(n=>n.pending_owner).map(n=>n.pending_owner));
 eq("source packet current pending parents",P.parents,Q.pending_parents);
 for(const [i,p] of Q.pending_parents.entries()){
  const key=i===0?"CAP":"RESET",api=d[key+"_API"],peer=d[key+"_PEER"],graph=d[key+"_CLOSURE"];
  eq(key+" current API pin",p.API,input.documents[key+"_API"]);eq(key+" current peer pin",p.peer,input.documents[key+"_PEER"]);eq(key+" current closure pin",p.closure,input.documents[key+"_CLOSURE"]);
  eq(key+" API exact source",api.subject.source,p.source);eq(key+" API exact driver",api.subject.driver,p.driver);
  eq(key+" peer exact source",peer.subject.source,p.source);eq(key+" peer exact driver",peer.subject.driver,p.driver);eq(key+" peer exact API",peer.subject.API,p.API);
  eq(key+" peer findings",peer.findings,[]);yes(key+" peer closed status",String(peer.status).includes("CLOSED"));
  eq(key+" imported full source",nodeMap[p.module].full_source_utf8,api.subject.full_source_utf8);
  eq(key+" exact API closure",api.dependency_closure.document,p.closure);
  for(const n of graph.nodes){const current=nodeMap[n.module];yes(key+" inherited module "+n.module,!!current);if(current){eq(key+" inherited source "+n.module,current.source,n.source);eq(key+" inherited whole bytes "+n.module,current.full_source_utf8,n.full_source_utf8);}}
 }
 eq("outside donor count",Q.qualified_donors_outside_import_cone.length,1);
 for(const x of Q.qualified_donors_outside_import_cone){yes("outside donor excluded from cone "+x.module,!nodeMap[x.module]);qualification("outside donor "+x.module,x.qualification,x.module,x.source,x.object);}
 eq("contract count",C.contracts.length,27);eq("public contract count",C.contracts.filter(r=>!r.private).length,23);
 eq("private donor contract count",C.contracts.filter(r=>r.private).length,4);eq("whole project owner count",C.whole_sources.length,11);
 const owners=Object.fromEntries(C.whole_sources.map(o=>[o.module,o]));
 for(const o of C.whole_sources){
  eq("whole owner hash "+o.module,H.textPin(o.full_source_utf8),o.source);
  if(o.pending_owner)eq("whole pending owner "+o.module,o.pending_owner,nodeMap[o.module].pending_owner);
  else qualification("whole owner "+o.module,o.qualification,o.module,o.source);
  eq("whole owner import status "+o.module,o.imported_owner,!!nodeMap[o.module]);
 }
 for(const [i,r] of C.contracts.entries()){
  const o=owners[r.module];yes("contract whole owner "+r.qualified_name,!!o);if(!o)continue;
  eq("contract index "+r.qualified_name,r.index,i);eq("contract source "+r.qualified_name,r.source,o.source);row("contract "+r.qualified_name,r,o.full_source_utf8);
  if(r.current_qualification.pending_owner)eq("contract pending owner "+r.qualified_name,r.current_qualification.pending_owner,o.pending_owner);
  else qualification("contract qualification "+r.qualified_name,r.current_qualification,r.module,r.source);
  if(r.private)eq("private donor usage "+r.qualified_name,r.usage_role,"private_literal_donor");
 }
 eq("four literal adapters",R.private_adapters.length,4);
 for(const r of R.private_adapters){
  const own=D.declarations.find(x=>x.name===r.local_name),donor=C.contracts.find(x=>x.qualified_name===r.donor);
  yes("literal donor exists "+r.local_name,!!own&&!!donor);if(!own||!donor)continue;
  eq("literal copied body "+r.local_name,own.full_declaration,r.full_declaration);
  eq("literal supplier body "+r.local_name,donor.full_declaration,r.full_declaration);
  eq("literal donor identity "+r.local_name,H.textPin(r.full_declaration),r.declaration_identity);
  eq("literal donor source "+r.local_name,r.source,donor.source);
  eq("literal donor extent "+r.local_name,r.own_source_extent,{source:pin,start_utf16:own.source_start_utf16,end_utf16:own.source_end_utf16,start_byte:own.source_start_byte,end_byte:own.source_end_byte});
  eq("literal donor imported-owner status "+r.local_name,r.imported_owner,!!nodeMap[donor.module]);
 }
 eq("all public supplier headers",R.public_suppliers.length,23);
 for(const x of R.public_suppliers){const r=C.contracts.find(r=>r.qualified_name===x.name);yes("public supplier callable "+x.name,!!r&&!r.private);if(r){eq("public supplier source "+x.name,x.source,r.source);eq("public supplier header "+x.name,x.full_header,r.full_header);}}
 eq("SDK contracts count",S.contracts.length,39);eq("SDK whole source count",S.whole_sources.length,11);eq("SDK release",S.release,"Lean 4.19.0");
 const sdkOwners=Object.fromEntries(S.whole_sources.map(o=>[o.module,o]));
 for(const o of S.whole_sources){eq("SDK whole source hash "+o.module,H.textPin(o.full_source_utf8),o.source);yes("official Lean4.19 SDK URL "+o.module,/^https:\/\/(?:github\.com\/leanprover\/lean4\/blob|raw\.githubusercontent\.com\/leanprover\/lean4)\/v4\.19\.0\/src\//.test(o.official_url));}
 for(const [i,r] of S.contracts.entries()){
  const o=sdkOwners[r.module];yes("SDK whole owner "+r.qualified_name,!!o);if(!o)continue;
  eq("SDK index "+r.qualified_name,r.index,i);eq("SDK owner source "+r.qualified_name,r.source,o.source);eq("SDK official source path "+r.qualified_name,(r.official_url||o.official_url).replace(/^https:\/\/(?:github\.com\/leanprover\/lean4\/blob|raw\.githubusercontent\.com\/leanprover\/lean4)\//,""),o.official_url.replace(/^https:\/\/(?:github\.com\/leanprover\/lean4\/blob|raw\.githubusercontent\.com\/leanprover\/lean4)\//,""));row("SDK "+r.qualified_name,r,o.full_source_utf8);
 }
 eq("inherited Omega pinned document",S.inherited_Omega_SDK.document,input.documents.SDK_OMEGA);
 eq("inherited thirty SDK rows",S.contracts.slice(0,30),d.PARENT_SDK.contracts.slice(0,30));
 eq("current Cap SDK owner",d.CAP_API.standard_library_contracts.document,input.documents.PARENT_SDK);
 eq("current Cap SDK count",d.PARENT_SDK.contracts.length,38);
 for(const x of S.generated_constructor_bindings){yes("generated constructor defining inductive "+x.name,S.contracts.some(r=>r.name===x.defining_inductive||r.qualified_name===x.defining_inductive));}
 eq("addition empty before",d.ADDITION.full_before_utf8,"");eq("addition before hash",d.ADDITION.before,H.textPin(""));
 eq("addition complete source",d.ADDITION.full_after_utf8,src);eq("addition source pin",d.ADDITION.after,pin);eq("addition complete driver",d.ADDITION.full_driver_utf8,driver);eq("addition driver pin",d.ADDITION.driver,driverPin);
 eq("source packet exact source",P.subject.source,pin);eq("source packet exact driver",P.subject.driver,driverPin);eq("source packet complete source",P.subject.full_source_utf8,src);eq("source packet complete driver",P.subject.full_driver_utf8,driver);
 eq("packet two full public headers",P.public_headers,D.declarations.filter(x=>!x.private).map(x=>x.full_header));
 eq("packet historical graph pin",P.original_finite_graph_source,input.documents.HISTORICAL_GRAPH);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("source-only zero "+k,P[k],0);
 for(const k of ["cut_equals_next_loop_port","digit_split_history","finite_table_checked","SCC_or_grid_replayed","cap_bound","returned_cycle_exclusion"])eq("scope excludes "+k,P.scope[k],false);
 for(const k of ["full_original_edge","actual_transition_witnesses","complete_residual_PairPath","terminal_and_true_center"])eq("scope retains "+k,P.scope[k],true);
 const hdr=D.declarations.find(x=>x.name==="nine_raw_cap_window_sound").full_header;
 const required=["(hRight : a.right = q0 :: q1 :: q2 :: R)","Transition e.port q0 s1","Transition s1 q1 s2","Transition s2 q2 u","PairPath u R Z e.finish","s2.high ≤ 1","u.high ≤ 1","(q2 + u.high) / 10 = s2.high","Terminal e.finish a.center","b.center = terminalCenter e.finish a.center","observedNines Y ≤ 2","Y = [9, 9, 9]","3 ≤ e.rightAdded","capWidth b + 6 ≤ capWidth a","observedWeight e.overflow Y = -6","motifPower [9] (e.rightAdded - 3) ++ b.right"];
 for(const x of required)yes("public exact retained clause "+x,hdr.includes(x));
 yes("correct bridge orientation",src.includes("e.bridge_layout.symm"));yes("correct center supplier retained",C.contracts.some(r=>r.name==="MotifEdge"&&r.full_declaration.includes("center_layout")));
 yes("all-nine actual residual invokes current reset",src.includes("nine_all_nine_prefix_reset e hInput hTarget hBridge"));
 yes("raw graph digit split is absent from public variables",!hdr.includes("(a u : Nat)"));
 eq("no historical table evaluation",input.historical_graph_execution,false);
 const OA=d.OLD_API,OG=d.OLD_CLOSURE,OC=d.OLD_CONTRACTS;
 eq("held raw source literal",src,OA.subject.full_source_utf8);eq("held raw driver literal",driver,OA.subject.full_driver_utf8);
 eq("all own declarations literal",D.declarations,OA.own_declarations);eq("all complete imported type records literal",T.types,OA.public_types);
 eq("all current raw SDK contracts literal",S,d.OLD_SDK);
 eq("retained whole peer exact source",d.OLD_PEER.subject.source,OA.subject.source);eq("retained whole peer exact driver",d.OLD_PEER.subject.driver,OA.subject.driver);eq("retained whole peer exact API",d.OLD_PEER.subject.API,input.documents.OLD_API);eq("retained whole peer findings",d.OLD_PEER.findings,[]);
 eq("all old project graph edges literal",G.edges,OG.edges);eq("all old standard graph edges literal",G.standard_edges,OG.standard_edges);eq("all old topological order literal",G.topological_order,OG.topological_order);
 eq("all qualified parent rows literal",Q.qualified_parent_rows,d.OLD_QUALIFICATION.qualified_parent_rows);
 for(const n of G.nodes)if(!n.pending_owner)eq("unchanged whole current owner "+n.module,n,OG.nodes.find(x=>x.module===n.module));
 for(const x of C.contracts){const o=OC.contracts.find(y=>y.qualified_name===x.qualified_name);eq("retained imported full header "+x.qualified_name,x.full_header,o.full_header);eq("retained imported full body "+x.qualified_name,x.full_declaration,o.full_declaration);if(x.module==="P196.OriginalMotifNineCapWindow"){const y=d.CAP_API.own_declarations.find(y=>y.qualified_name===x.qualified_name);for(const k of ["source","source_start_utf16","source_end_utf16","source_start_byte","source_end_byte","header_identity","declaration_identity"])eq("current Cap extent "+x.qualified_name+" "+k,x[k],y[k]);}}
 return {schema:"P196.complete-source-static-checks.v1",status:findings.length?"STATIC_FINDINGS":"STATIC_EXACT_NO_FINDINGS",subject,comparisons:checks.length,mathematical_topics:[
  "Actual original three-transition path with full arbitrary residual",
  "Complementary nine-loop carries and first strict coefficient",
  "Actual binary reverse carries and true overflow delay",
  "Literal flat and growth raw-three-output formulas",
  "Visible strict removal zero/one/two with exact cap debt",
  "All-nine flat reset, lower width debt and unseen-tail equation",
  "Complete terminal and true-center retention",
  "Current qualified and pending supplier separation without table execution"
 ],checks,findings,native_invocations:0,source_compiler_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0};
}