
function checkOrbitCluster(D,H,maskLean) {
 const checks=[],eq=H.equal,ok=(name,pass)=>checks.push({name,pass:!!pass}),flat=s=>s.replace(/\s+/g,"");
 const S=D.source.raw,V=D.driver.raw,ds=D.declarations.declarations,ts=D.types.public_types,C=D.closure.modules,cs=D.contracts.contracts;
 ok("Root source",eq(H.textPin(S),D.subject.source));ok("Root driver",eq(H.textPin(V),D.subject.driver));ok("Root packet",eq(D.root_packet.subject,D.subject));
 ok("body peer subject",eq(D.body_peer.subject.source,D.subject.source)&&eq(D.body_peer.subject.driver,D.subject.driver));ok("body peer zero findings",D.body_peer.findings.length===0);
 ok("body peer API pending qualification",D.body_peer.status==="BODY_AND_FOUR_FULL_DRIVER_TYPES_REVIEWED_CURRENT_API_PENDING");
 ok("8 declarations",ds.length===8);ok("4 private",ds.filter(d=>d.private).length===4);ok("4 public",ds.filter(d=>!d.private).length===4);
 for(const d of ds){
  ok("complete extent "+d.name,S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ok("UTF8 extent "+d.name,H.utf8(S.slice(0,d.source_start_utf16)).length===d.source_start_byte&&H.utf8(S.slice(0,d.source_end_utf16)).length===d.source_end_byte);
  ok("header prefix "+d.name,d.full_declaration.startsWith(d.full_header+" :="));
  ok("header digest "+d.name,eq(H.textPin(d.full_header),d.header_identity));ok("body digest "+d.name,eq(H.textPin(d.full_declaration),d.declaration_identity));
  const p=D.body_peer.declarations.find(x=>x.name===d.name);ok("peer full header "+d.name,p?.header===d.full_header&&p.private===d.private&&p.kind===d.kind);
 }
 ok("4 full types",ts.length===4);
 for(let i=0;i<ts.length;i++){
  const t=ts[i],d=ds.find(x=>x.qualified_name===t.qualified_name);
  ok("full type/header "+d.name,t.complete_source_header===d.full_header&&t.complete_source_type===d.full_type);
  ok("type owners "+d.name,eq(t.source,D.subject.source)&&eq(t.driver,D.subject.driver));
  ok("example complete extent "+d.name,V.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
  ok("example digest "+d.name,eq(H.textPin(t.complete_imported_example),t.imported_example_identity));
  let expected;
  if(i<2){
   const binders=d.full_type.replace(/:\s*Prop$/,"").trim(),body=d.full_declaration.slice(d.full_declaration.indexOf(":=")+2).trim();
   expected="example "+binders+" : "+d.name+" "+d.explicit_arguments.join(" ")+" = ("+body+") := rfl";
   ok("rfl definition equality "+d.name,t.binding_kind==="DEFINITION_EQUALITY_RFL");
  }else{expected="example "+d.full_type+" := "+d.name+" "+d.explicit_arguments.join(" ");ok("full theorem example "+d.name,t.binding_kind==="FULL_THEOREM_TYPE_APPLICATION");}
  ok("complete example binding "+d.name,flat(expected)===flat(t.complete_imported_example));
 }
 const sa=[...S.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:D.subject.namespace+"."+m[1]),da=[...V.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ok("2 ordered audits",sa.length===2&&eq(sa,da)&&eq(sa,D.types.ordered_audits)&&eq(sa,D.declarations.ordered_audits));
 ok("source addition inverse",D.addition.source.before===""&&D.addition.source.after===S&&eq(D.addition.source.after_identity,H.textPin(S)));
 ok("driver addition inverse",D.addition.driver.before===""&&D.addition.driver.after===V&&eq(D.addition.driver.after_identity,H.textPin(V)));
 const imports=s=>[...maskLean(s).matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 ok("two direct imports",eq(imports(S),["P196.CarrySwitchConditionedActual","P196.CarrySwitchOriginalPeriodicFamily"]));ok("driver import",eq(imports(V),[D.subject.module]));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false"])ok("source and driver "+opt,S.includes(opt)&&V.includes(opt));
 ok("source proof tokens",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(maskLean(S)));ok("driver proof tokens",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(maskLean(V)));
 ok("37 unique modules",C.length===37&&new Set(C.map(x=>x.module)).size===37);ok("topological order",eq(C.map(x=>x.module),D.closure.topological_order));
 const seen=new Set(),prior=C.filter(x=>x.object);
 ok("36 qualified providers",prior.length===36);ok("no pending parents",C.filter(x=>!x.object&&x.module!==D.subject.module).length===0);
 ok("own source pending",C.at(-1).module===D.subject.module&&C.at(-1).status==="SOURCE_ONLY_NATIVE_UNINVOKED"&&C.at(-1).object===null);
 ok("28869680 provider object bytes",prior.reduce((s,x)=>s+x.object.bytes,0)===28869680);
 for(const r of C){
  ok("dependency order "+r.module,r.imports.every(m=>m==="Std"||seen.has(m)));seen.add(r.module);if(!r.object)continue;
  const g=D.root_graph.modules[r.current_graph_locator.path[1]],p=D.actual59.providers[r.current_qualified_provider.path[1]],raw=D.sources[r.source.git_blob].raw;
  ok("graph identity "+r.module,g?.module===r.module&&eq(g.source,r.source)&&eq(g.imports,r.imports));
  ok("qualified source/object "+r.module,p?.module===r.module&&eq(p.source,r.source)&&eq(p.object,r.object));
  ok("original scope "+r.module,r.current_qualified_provider.original_scope_unchanged===true&&eq(r.qualification,g.qualification));
  ok("whole source "+r.module,eq(H.textPin(raw),r.source));ok("source imports "+r.module,eq(imports(raw),r.imports));
 }
 ok("exact reachable cone",(()=>{const by=new Map(C.map(x=>[x.module,x])),reach=new Set();const walk=m=>{if(m==="Std"||reach.has(m))return;reach.add(m);by.get(m).imports.forEach(walk);};walk(D.subject.module);return reach.size===37&&C.every(x=>reach.has(x.module));})());
 ok("no contact dependency",C.every(r=>!r.module.includes("Contact")));
 ok("current 59 pool",D.actual59.providers.length===59&&D.actual59.counts.providers===59);ok("current 38932776 bytes",D.actual59.providers.reduce((s,r)=>s+r.object.bytes,0)===38932776);
 ok("current962",D.context.count===962&&D.context.excluded_source_ids.length===962&&new Set(D.context.excluded_source_ids).size===962);ok("own source unconsumed",!D.context.excluded_source_ids.includes(D.subject.source.git_blob));
 ok("actual36 one admission",D.adoption.source_and_type_admissions.length===1&&D.adoption.provider_count_after_admission===59);
 ok("25 full contracts",cs.length===25);ok("20 inherited contracts",D.contracts.reused_contract_indices.length===20);
 for(let i=0;i<cs.length;i++){
  const r=cs[i],raw=D.sources[r.source.git_blob].raw,c=C.find(x=>x.module===r.module),p=D.actual59.providers[r.current_owner_locator.path[1]];
  ok("contract source "+r.qualified_name,eq(c.source,r.source));
  ok("contract full extent "+r.qualified_name,raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ok("contract header "+r.qualified_name,r.full_declaration.startsWith(r.full_header));
  ok("contract header digest "+r.qualified_name,eq(H.textPin(r.full_header),r.header_identity));ok("contract body digest "+r.qualified_name,eq(H.textPin(r.full_declaration),r.declaration_identity));
  ok("contract actual owner "+r.qualified_name,p?.module===r.module&&eq(p.source,r.source)&&r.current_owner_locator.path[1]>=0);
  if(i<20){const old=D.donor_contracts.contracts[D.contracts.reused_contract_indices[i]];ok("literal inherited contract "+r.qualified_name,r.full_declaration===old.full_declaration&&r.full_header===old.full_header&&r.source_start_utf16===old.source_start_utf16&&r.source_end_utf16===old.source_end_utf16);}
 }
 ok("five requested additions",eq(cs.slice(20).map(x=>x.name),["rank","Downward","coordinateMatch_downward","extends_reverse_of_rank_le","conditioned_actual_profile"]));
 ok("12 defining suppliers",D.suppliers.suppliers.length===12);
 for(const r of D.suppliers.suppliers){
  const p=D.actual59.providers[r.qualification.path[1]];ok("whole supplier "+r.module,eq(H.textPin(r.complete_source_utf8),r.source));
  ok("supplier original row "+r.module,eq(r.original_qualified_record,p));ok("supplier contract indices "+r.module,r.contracts.every(x=>cs[x.index].module===r.module&&cs[x.index].qualified_name===x.qualified_name));
 }
 const findings=checks.filter(x=>!x.pass);
 return {schema:"P196_ORIGINAL_ORBIT_CLUSTER_AUTHOR_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"PASS_SOURCE_AND_DRIVER_UNCHANGED_NATIVE_PENDING",comparisons:checks.length,findings,checks,execution:{Lean:0,native:0,provider:0,imported_type_driver:0,original_endpoints:0},limits:"Text, identity, complete-contract and dependency checks; no successful Lean compilation is claimed."};
}
