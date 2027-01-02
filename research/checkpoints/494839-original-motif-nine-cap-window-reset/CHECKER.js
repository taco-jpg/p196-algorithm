function audit(input, rawByBlob, H){
 const checks=[],findings=[];function eq(label,a,b){const ok=H.equal(a,b);checks.push({label,ok});if(!ok)findings.push({label,actual:a,expected:b});}const yes=(n,x)=>eq(n,!!x,true);
 const d={};for(const[k,p]of Object.entries(input.documents)){const raw=rawByBlob[p.git_blob];yes("present "+k,typeof raw==="string");if(typeof raw!=="string")continue;eq("hash "+k,H.textPin(raw),p);d[k]=k==="SOURCE"||k==="DRIVER"?raw:JSON.parse(raw);}
 const decl=d.DECLARATIONS.declarations,types=d.TYPES.types,g=d.CLOSURE,providers=d.PROVIDERS.providers,pending=d.QUALIFICATION.pending_parent;
 const audit=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 eq("two own declarations",decl.length,2);eq("two full types",types.length,2);eq("source audits",audit(d.SOURCE),decl.map(r=>r.qualified_name));eq("driver audits",audit(d.DRIVER),audit(d.SOURCE));
 yes("no forbidden proof tokens",!/\b(sorry|admit|unsafe|axiom|native_decide)\b/.test(d.SOURCE));
 function row(label,r,raw){
  eq(label+" full slice",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(label+" start byte",H.utf8(raw.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  eq(label+" end byte",H.utf8(raw.slice(0,r.source_end_utf16)).length,r.source_end_byte);
  eq(label+" body identity",H.textPin(r.full_declaration),r.declaration_identity);
  eq(label+" header identity",H.textPin(r.full_header),r.header_identity);yes(label+" header literal",r.full_declaration.startsWith(r.full_header));
 }
 for(const r of decl){row("own "+r.name,r,d.SOURCE);eq("own pin "+r.name,r.source,input.documents.SOURCE);}
 for(const t of types){const r=decl.find(r=>r.qualified_name===t.qualified_name);eq("full source type "+t.name,t.complete_source_type,r.full_header);eq("source type extent "+t.name,d.SOURCE.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
  eq("source type start byte "+t.name,H.utf8(d.SOURCE.slice(0,t.source_start_utf16)).length,t.source_start_byte);eq("source type end byte "+t.name,H.utf8(d.SOURCE.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  eq("driver type extent "+t.name,d.DRIVER.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);eq("driver type start byte "+t.name,H.utf8(d.DRIVER.slice(0,t.driver_start_utf16)).length,t.driver_start_byte);eq("driver type end byte "+t.name,H.utf8(d.DRIVER.slice(0,t.driver_end_utf16)).length,t.driver_end_byte);
  eq("driver header "+t.name,t.complete_imported_example.split(":=")[0].trimEnd(),t.complete_driver_type_header);
  eq("all quantified tokens "+t.name,t.complete_driver_type_header.slice("example".length).trim(),r.full_header.slice(("theorem "+r.name).length).trim());
  eq("type digest "+t.name,H.textPin(t.complete_imported_type),t.type_identity);eq("example digest "+t.name,H.textPin(t.complete_imported_example),t.example_identity);
 }
 eq("47 graph nodes",g.nodes.length,47);eq("45 qualified parents",g.nodes.filter(n=>n.qualification).length,45);eq("one pending parent",g.nodes.filter(n=>n.pending_owner).length,1);
 const modules=new Set(g.nodes.map(n=>n.module));for(const n of g.nodes){
  eq("graph full source "+n.module,H.textPin(n.full_source_utf8),n.source);eq("graph literal imports "+n.module,[...n.full_source_utf8.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),n.imports);
  for(const p of n.imports)if(p.startsWith("P196.")){yes("graph closure "+n.module+" -> "+p,modules.has(p));yes("graph order "+n.module+" -> "+p,g.topological_order.indexOf(p)<g.topological_order.indexOf(n.module));}
  if(n.qualification){const q=n.qualification,ix=q.path[1],r=providers[ix];yes("provider index "+n.module,Number.isInteger(ix)&&ix>=0);eq("provider authority "+n.module,q.document,input.documents.PROVIDERS);eq("provider row "+n.module,q.record,r);eq("provider module "+n.module,r.module,n.module);eq("provider source "+n.module,r.source,n.source);eq("provider object "+n.module,r.object,n.object);}
  else if(n.pending_owner){eq("pending current owner "+n.module,n.pending_owner,pending);eq("pending source "+n.module,n.source,pending.source);eq("pending no object "+n.module,n.object,null);}
  else {eq("only own uncompiled",n.module,input.module);eq("own current source",n.source,input.documents.SOURCE);eq("own no object",n.object,null);}
 }
 eq("pending exact source",pending.source,d.PARENT_API.subject.source);eq("pending exact driver",pending.driver,d.PARENT_API.subject.driver);eq("pending exact API",pending.API,input.documents.PARENT_API);eq("pending exact peer",pending.peer,input.documents.PARENT_PEER);
 eq("pending peer source",d.PARENT_PEER.subject.source,pending.source);eq("pending peer driver",d.PARENT_PEER.subject.driver,pending.driver);eq("pending peer API",d.PARENT_PEER.subject.API,pending.API);eq("pending peer zero mismatches",d.PARENT_PEER.mismatches,0);eq("pending peer closed status",d.PARENT_PEER.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
 eq("16 public contracts",d.CONTRACTS.contracts.length,16);eq("five whole owners",d.CONTRACTS.whole_sources.length,5);
 const graphMap=new Map(g.nodes.map(n=>[n.module,n]));
 for(const s of d.CONTRACTS.whole_sources){eq("contract whole hash "+s.module,H.textPin(s.full_source_utf8),s.source);eq("contract whole graph source "+s.module,s.full_source_utf8,graphMap.get(s.module)?.full_source_utf8);}
 for(const r of d.CONTRACTS.contracts){const n=graphMap.get(r.module);row("contract "+r.qualified_name,r,n.full_source_utf8);eq("contract source "+r.qualified_name,r.source,n.source);yes("public contract "+r.qualified_name,!r.private);
  if(n.pending_owner)eq("contract pending current owner "+r.qualified_name,r.current_qualification.pending_owner,pending);
  else {eq("contract qualification row "+r.qualified_name,r.current_qualification.complete_original_scope,n.qualification.record);eq("contract qualification selector "+r.qualified_name,r.current_qualification.path,n.qualification.path);eq("contract qualification authority "+r.qualified_name,r.current_qualification.authority,input.documents.PROVIDERS);}
 }
 eq("SDK30 inherited complete",d.SDK.contracts.length,30);eq("SDK11 whole sources",d.SDK.whole_sources.length,11);
 for(const s of d.SDK.whole_sources)eq("SDK whole source "+s.module,H.textPin(s.full_source_utf8),s.source);
 for(const r of d.SDK.contracts){const s=d.SDK.whole_sources.find(s=>s.module===r.module);eq("SDK full body "+r.qualified_name,s.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq("SDK full header digest "+r.qualified_name,H.textPin(r.full_header),r.header_identity);yes("SDK full header prefix "+r.qualified_name,r.full_declaration.startsWith(r.full_header));}
 eq("whole addition empty",d.ADDITION.full_before_utf8,"");eq("whole addition current",d.ADDITION.full_after_utf8,d.SOURCE);eq("whole addition driver",d.ADDITION.full_driver_utf8,d.DRIVER);
 eq("source packet source",d.SOURCE_PACKET.subject.full_source_utf8,d.SOURCE);eq("source packet driver",d.SOURCE_PACKET.subject.full_driver_utf8,d.DRIVER);
 eq("no private donor",d.REUSE.private_adapters,[]);
 const main=decl.find(r=>r.name==="nine_cap_window_reset").full_header;
 for(const s of ["hRoom : K ≤ a.right.length","hSourceCore : a.right.head? ≠ some 9","hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R","PairPath u (a.right.drop K) Z e.finish","Terminal e.finish a.center","b.center = terminalCenter e.finish a.center","e.rightAdded - K","observedWeight e.overflow Y = -(2 * (K : Int))"])yes("retained exact scope "+s,main.includes(s));
 return {schema:"p196.window-reset-static-checks.v1",subject:{source:input.documents.SOURCE,driver:input.documents.DRIVER},comparisons:checks.length,checks,findings,execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0},scope:"Exact source/type/owner/contract checks only; no Lean elaboration or kernel evaluation."};
}
