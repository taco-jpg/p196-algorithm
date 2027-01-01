
function checkOrbitForward(D,H,maskLean) {
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=H.equal,flat=s=>s.replace(/\s+/g,""),imports=s=>[...maskLean(s).matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const S=D.source.raw,V=D.driver.raw,ds=D.declarations.declarations,ts=D.types.public_types,C=D.closure.modules,cs=D.contracts.contracts;
 ok("Root source exact",eq(H.textPin(S),D.subject.source)&&eq(D.packet.subject.source,D.subject.source));
 ok("Root driver exact",eq(H.textPin(V),D.subject.driver)&&eq(D.packet.subject.driver,D.subject.driver));
 ok("Root namespace/module",D.packet.subject.module===D.subject.module&&D.packet.subject.namespace===D.subject.namespace);
 ok("body peer exact files",eq(D.body_peer.subject.source,D.subject.source)&&eq(D.body_peer.subject.driver,D.subject.driver));ok("body peer no findings",D.body_peer.findings.length===0);
 ok("two public declarations",ds.length===2&&ds.every(x=>!x.private&&x.kind==="theorem"));ok("two complete examples",ts.length===2);
 for(const d of ds){
  ok("declaration extent "+d.name,S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ok("declaration byte extent "+d.name,H.utf8(S.slice(0,d.source_start_utf16)).length===d.source_start_byte&&H.utf8(S.slice(0,d.source_end_utf16)).length===d.source_end_byte);
  ok("complete declaration header "+d.name,d.full_declaration.startsWith(d.full_header+" := by"));
  ok("header digest "+d.name,eq(H.textPin(d.full_header),d.header_identity));ok("body digest "+d.name,eq(H.textPin(d.full_declaration),d.declaration_identity));
  const p=D.body_peer.declarations.find(x=>x.name===d.name);ok("body-peer exact header/extent "+d.name,p?.full_header===d.full_header&&eq(p.source_extent_utf16,[d.source_start_utf16,d.source_end_utf16]));
 }
 for(const t of ts){
  const d=ds.find(x=>x.qualified_name===t.qualified_name),expected="example "+d.full_type+" := "+d.name+" "+d.explicit_arguments.join(" ");
  ok("full source type "+d.name,t.complete_source_header===d.full_header&&t.complete_source_type===d.full_type);
  ok("full driver extent "+d.name,V.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
  ok("full driver digest "+d.name,eq(H.textPin(t.complete_imported_example),t.imported_example_identity));
  ok("whole type/example application "+d.name,flat(expected)===flat(t.complete_imported_example));
  ok("source/driver exact type owners "+d.name,eq(t.source,D.subject.source)&&eq(t.driver,D.subject.driver));
 }
 const sa=[...S.matchAll(/^#print axioms (\S+)$/gm)].map(m=>D.subject.namespace+"."+m[1]),da=[...V.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ok("two identical ordered audits",sa.length===2&&eq(sa,da)&&eq(sa,D.types.ordered_audits)&&eq(sa,D.packet.ordered_audits));
 ok("two direct imports",eq(imports(S),["P196.CarrySwitchOriginalOrbitCluster","P196.CarrySwitchOriginalNondepletingTail"]));ok("one driver import",eq(imports(V),[D.subject.module]));
 ok("complete source inverse",D.addition.source.before===""&&D.addition.source.after===S&&eq(D.addition.source.after_identity,H.textPin(S)));
 ok("complete driver inverse",D.addition.driver.before===""&&D.addition.driver.after===V&&eq(D.addition.driver.after_identity,H.textPin(V)));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false"])ok("source/driver "+opt,S.includes(opt)&&V.includes(opt));
 ok("source code tokens",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(maskLean(S)));ok("driver code tokens",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(maskLean(V)));
 ok("54 unique dependency modules",C.length===54&&new Set(C.map(x=>x.module)).size===54);ok("topological order exact",eq(C.map(x=>x.module),D.closure.topological_order));
 const qualified=C.filter(x=>x.object),pending=C.filter(x=>!x.object),seen=new Set();
 ok("52 qualified prior modules",qualified.length===52);ok("one parent plus own pending",pending.length===2&&pending[0].module===D.cluster_API.subject.module&&pending[1].module===D.subject.module);
 ok("37019584 prior object bytes",qualified.reduce((s,r)=>s+r.object.bytes,0)===37019584);
 for(const r of C){
  ok("imports earlier "+r.module,r.imports.every(x=>x==="Std"||seen.has(x)));seen.add(r.module);
  if(!r.object)continue;
  const g=D.graph.modules[r.current_graph_locator.path[1]],p=D.pool.providers[r.current_qualified_provider.path[1]],raw=D.sources[r.source.git_blob].raw;
  ok("current graph exact "+r.module,g?.module===r.module&&eq(g.source,r.source)&&eq(g.imports,r.imports));
  ok("actual provider source/object "+r.module,p?.module===r.module&&eq(p.source,r.source)&&eq(p.object,r.object));
  ok("original scope literal "+r.module,eq(r.qualification,g.qualification)&&r.current_qualified_provider.original_scope_unchanged===true);
  ok("whole source identity "+r.module,eq(H.textPin(raw),r.source));ok("whole source import list "+r.module,eq(imports(raw),r.imports));
 }
 ok("exact reachable closure",(()=>{const by=new Map(C.map(x=>[x.module,x])),reach=new Set();const visit=m=>{if(m==="Std"||reach.has(m))return;reach.add(m);by.get(m).imports.forEach(visit);};visit(D.subject.module);return reach.size===54&&C.every(r=>reach.has(r.module));})());
 ok("pending Cluster source/API bound",eq(pending[0].source,D.cluster_API.subject.source)&&eq(pending[0].current_API,D.cluster_API_pin));
 ok("Cluster closed peer source",eq(D.cluster_peer.subject.source,D.cluster_API.subject.source));
 ok("Cluster closed peer driver",eq(D.cluster_peer.subject.driver,D.cluster_API.subject.driver));
 ok("Cluster closed peer API",eq(D.cluster_peer.subject.API,D.cluster_API_pin)&&D.cluster_peer.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
 ok("unchanged original36 59 pool",D.pool.providers.length===59&&D.pool.counts.object_bytes===38932776);
 ok("unchanged962 consumption",D.context.count===962&&D.context.excluded_source_ids.length===962&&new Set(D.context.excluded_source_ids).size===962);
 ok("own source unconsumed",!D.context.excluded_source_ids.includes(D.subject.source.git_blob));
 ok("Cluster source unconsumed",!D.context.excluded_source_ids.includes(D.cluster_API.subject.source.git_blob));
 ok("14 defining contracts",cs.length===14);
 for(const r of cs){
  const raw=D.sources[r.source.git_blob].raw;
  ok("full contract extent "+r.qualified_name,raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ok("full contract header "+r.qualified_name,r.full_declaration.startsWith(r.full_header));
  ok("contract header digest "+r.qualified_name,eq(H.textPin(r.full_header),r.header_identity));ok("contract body digest "+r.qualified_name,eq(H.textPin(r.full_declaration),r.declaration_identity));
  if(r.current_owner_status==="EXISTING_QUALIFIED_PROVIDER_SCOPE_UNCHANGED"){const p=D.pool.providers[r.current_owner_locator.path[1]];ok("contract qualified owner "+r.qualified_name,p?.module===r.module&&eq(p.source,r.source));}
  else ok("contract Cluster pending owner "+r.qualified_name,r.module===D.cluster_API.subject.module&&eq(r.current_owner_API,D.cluster_API_pin)&&eq(r.current_source_peer.document,D.cluster_peer_pin));
 }
 const at=cs.find(x=>x.name==="CandidateAt"),real=cs.find(x=>x.name==="Realizes"),body=x=>x.full_declaration.slice(x.full_declaration.indexOf(":=")+2);
 ok("CandidateAt and Realizes literal proposition",flat(body(at))===flat(body(real)));
 const it=cs.find(x=>x.name==="iterate");ok("canonical equation-style iterate header",it.full_header==="def iterate {α : Type u} (F : α → α) : Nat → α → α");
 ok("seven body supplier extents preserved",D.body_peer.contracts.every(p=>{const r=cs.find(x=>x.name===p.name);return r&&eq(p.source,r.source)&&eq(p.source_extent_utf16,[r.source_start_utf16,r.source_end_utf16]);}));
 ok("nine whole defining sources",D.suppliers.suppliers.length===9);
 for(const r of D.suppliers.suppliers){ok("whole defining source "+r.module,eq(H.textPin(r.complete_source_utf8),r.source));ok("supplier contract positions "+r.module,r.contracts.every(x=>cs[x.index].module===r.module&&cs[x.index].qualified_name===x.qualified_name));}
 const findings=checks.filter(x=>!x.pass);return{schema:"P196_ORIGINAL_ORBIT_FORWARD_AUTHOR_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"PASS_SOURCE_AND_DRIVER_UNCHANGED_NATIVE_PENDING",comparisons:checks.length,findings,checks,execution:{Lean:0,native:0,provider:0,imported_type_driver:0,original_endpoints:0},limits:"Text and data verification only. Prior native scopes are preserved; Cluster and OrbitForward remain uncompiled."};
}
