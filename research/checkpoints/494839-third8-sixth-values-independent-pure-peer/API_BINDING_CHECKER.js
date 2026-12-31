function checkSixthAuthorAPI(x, textPin) {
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pe=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const {api,index,map,inverse,derivation,base,own}=x, raw=base.source.raw;
 ck("api.subject.source",pe(api.subject.source,base.source.pin));
 ck("api.subject.module",api.subject.module===base.work.module);
 ck("api.subject.status",api.subject.status==="SOURCE_ONLY_NEVER_INVOKED");
 ck("api.imports",eq(api.subject.imports,Array.from(raw.matchAll(/^import (.+)$/gm),m=>m[1])));
 ck("api.options",eq(api.subject.options,Array.from(raw.matchAll(/^set_option .+$/gm),m=>m[0])));
 ck("api.audits",eq(api.subject.audits.map(a=>a.command),base.work.audits.map(n=>"#print axioms "+n)));
 for(const a of api.subject.audits)ck("audit.expected."+a.name,a.expected_output_name==="W20ScalarT240.Terminal5TenEightSixthValues."+a.name);
 ck("api.own.count",api.own_declarations.length===45);
 const owned=new Map(own.map(d=>[d.source_start_utf16,d]));
 for(const d of api.own_declarations){
  const key=d.name,q=owned.get(d.source_start_utf16);
  ck("own.source."+key,pe(d.source,base.source.pin));
  ck("own.span."+key,raw.startsWith(d.full_declaration,d.source_start_utf16));
  ck("own.hash."+key,pe(textPin(d.full_declaration),d.declaration_identity));
  ck("own.header."+key,!!q&&d.full_type===q.full_type);
  ck("own.kind."+key,!!q&&d.kind===q.kind&&d.visibility===q.visibility);
  ck("own.body_prefix."+key,!!q&&d.full_declaration.trimEnd().startsWith(q.full_declaration.trimEnd()));
  ck("own.named_extent."+key,!!q&&(d.full_declaration.trim()===q.full_declaration.trim()||["Gate5","Gate9","Gate13","Gate17"].includes(d.name)));
 }
 ck("api.provider_count",api.whole_sources.length===7);
 const sources=new Map([[base.work.module,{module:base.work.module,source:base.source.pin,full_source:raw,imports:api.subject.imports}],...base.providers.map(p=>[p.module,p])]);
 for(const s of api.whole_sources){
  const q=sources.get(s.module);
  ck("whole.source."+s.module,!!q&&pe(s.source,q.source));
  ck("whole.body."+s.module,!!q&&s.full_source===q.full_source);
  ck("whole.imports."+s.module,!!q&&eq(s.imports,q.imports));
 }
 ck("api.retained.count",api.retained_defining_contracts.length===92);
 const retained=new Map(base.retained_contracts.map(d=>[d.module+"."+d.name,d]));
 for(const d of api.retained_defining_contracts){
  const key=d.module+"."+d.name,q=retained.get(key);
  ck("retained.source."+key,!!q&&pe(d.source,q.source));
  ck("retained.body."+key,!!q&&d.full_declaration===q.full_declaration);
  ck("retained.type."+key,!!q&&d.full_type===q.full_type);
  ck("retained.hash."+key,pe(textPin(d.full_declaration),d.declaration_identity));
 }
 for(const d of api.direct_defining_contracts){
  const key=d.module+"."+d.name,q=retained.get(key);
  ck("direct.whole."+key,!!q&&d.full_declaration===q.full_declaration&&d.full_type===q.full_type&&pe(d.source,q.source));
 }
 const B=api.dependency_boundary;
 ck("graph.node_count",B.nodes.length===7);
 const graphEdges=[];
 for(const n of B.nodes){
  const s=sources.get(n.module),self=n.module===base.work.module;
  ck("graph.identity."+n.module,!!s&&pe(n.source,s.source)&&eq(n.imports,s.imports));
  ck("graph.status."+n.module,n.status===(self?"OWN_SOURCE_ONLY_OUTSIDE66":"ACCEPTED1084"));
  for(const to of n.imports)graphEdges.push({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"});
 }
 ck("graph.edges",eq(B.edges,graphEdges));
 ck("graph.sdk",eq(B.sdk,["Std"]));
 ck("graph.counts",B.project_modules===7&&B.project_import_edges===7&&B.sdk_import_edges===1&&B.pending_external_project_sources===0);
 ck("baseline.registry",api.baseline.registry.git_blob==="414000fb6dcdfb42574df660ee0f4e567b5fe41f");
 ck("baseline.consumption",api.baseline.consumed.git_blob==="89ba6617730ed3fcea805d15608150671ac62604");
 ck("baseline.selection",api.baseline.native65_selection.git_blob==="af1bcbb86ff133625f91886bf752ab80de15273b");
 ck("work.pin",pe(api.root_work,x.work_pin));
 for(const [k,v]of Object.entries(api.root_evidence))ck("root_evidence."+k,pe(v,base.work[k]));
 ck("inverse.pin",pe(api.inverse,x.inverse_pin));
 ck("inverse.forward",inverse.forward.operation==="create_new_module"&&inverse.forward.before===null&&inverse.forward.after===raw);
 ck("inverse.reverse",inverse.reverse.operation==="remove_exact_new_module"&&inverse.reverse.before===raw&&inverse.reverse.after===null);
 ck("inverse.identity",pe(inverse.source,base.source.pin)&&inverse.module===base.work.module&&inverse.existing_sources_changed===0);
 ck("derivation.full",eq(api.derivation,derivation));
 ck("derivation.pairs",eq(derivation.pairs,base.work.pairs)&&eq(derivation.allowed,base.work.allowed));
 ck("derivation.counts",derivation.excluded_candidate_triples===28&&derivation.retained_candidate_triples===48);
 ck("derivation.inlets",eq(derivation.inlets.phase_indices,[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20])&&eq(derivation.inlets.source_depths,[6,6,6,6,5,5,5,5,4,4,4,4,3,3,3,3])&&eq(derivation.inlets.target_depths,[6,6,6,5,5,5,5,4,4,4,4,3,3,3,3,2])&&derivation.inlets.identifications.length===0);
 ck("derivation.pending_actual",api.actual_attachment_boundary.startsWith("Pending."));
 ck("index.source",pe(index.subject.source,base.source.pin));
 ck("index.api",pe(index.api,x.api_pin));
 ck("index.inverse",pe(index.inverse,x.inverse_pin));
 ck("map.index",pe(map.index,x.index_pin));
 ck("map.handoff",pe(map.handoff,x.handoff_pin));
 const paths=new Set();for(const f of map.files){ck("map.path_unique."+f.path,!paths.has(f.path));paths.add(f.path);ck("map.pin_format."+f.path,/^[0-9a-f]{40}$/.test(f.git_blob)&&Number.isInteger(f.bytes)&&/^[0-9a-f]{64}$/.test(f.sha256));}
 for(const f of index.files)ck("index.placement."+f.path,map.files.some(m=>m.path===f.path&&pe(m,f)));
 ck("map.includes_index",map.files.some(f=>f.git_blob===x.index_pin.git_blob));
 ck("map.includes_handoff",map.files.some(f=>f.git_blob===x.handoff_pin.git_blob));
 ck("parent.peer",api.intended_actual_parent.closed_peer.git_blob==="a57699037ddbe1aeab7775e2a13ff8bff79f7b23");
 ck("parent.pending_attachment",api.intended_actual_parent.source.git_blob==="0af5aaa94f91c1e4fe9379163f0bb6241180c21e"&&api.intended_actual_parent.qualification.includes("Context only"));
 return {schema:"P196_SIXTH_VALUES_INDEPENDENT_AUTHOR_API_BINDINGS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.ok),source_changes:0,invocations:0};
}
