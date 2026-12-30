function checkFiveSixPacket(input,P){
 const checks=[],check=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const pin=(name,raw,id)=>{const p=P.textPin(raw);for(const k of ["git_blob","bytes","sha256"])check(name+"."+k,p[k]===id[k]);};
 const a=input.api.parsed,idx=input.index.parsed;
 pin("api",input.api.raw,input.api.identity);pin("index",input.index.raw,input.index.identity);
 check("index.complete_api",P.equal(idx.complete_api,input.api.identity));
 const sources=new Map(a.whole_sources.map(s=>[s.module,s]));
 const nodes=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
 check("whole.unique",sources.size===a.whole_sources.length);
 check("nodes.unique",nodes.size===a.current_boundary.nodes.length);
 for(const s of a.whole_sources){
  pin("whole."+s.module,s.full_source,s.source);
  const imports=[...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  check("whole.imports."+s.module,P.equal(imports,s.imports));
  check("whole.node."+s.module,P.equal(s.source,nodes.get(s.module)?.source));
  check("whole.nodeimports."+s.module,P.equal(s.imports,nodes.get(s.module)?.imports));
 }
 for(let i=0;i<a.subjects.length;i++){
  const s=a.subjects[i],remote=input.subjects[i];
  pin("subject."+s.module,remote.raw,s.source);
  check("subject.whole."+s.module,s.full_source===remote.raw&&sources.get(s.module)?.full_source===remote.raw);
  const imports=[...remote.raw.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  const options=[...remote.raw.matchAll(/^set_option\s+.*$/gm)].map(m=>m[0]);
  const ns=(remote.raw.match(/^namespace\s+(\S+)/m)||[])[1];
  const audits=[...remote.raw.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1].startsWith(ns+".")?m[1]:ns+"."+m[1]);
  check("subject.imports."+s.module,P.equal(imports,s.imports));
  check("subject.options."+s.module,P.equal(options,s.options));
  check("subject.audits."+s.module,P.equal(audits,s.audits));
  const starts=[...remote.raw.matchAll(/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|instance|elab)\s+([^\s(:]+)/gm)];
  const own=a.own_declarations.filter(d=>d.module===s.module);
  check("subject.declaration_inventory."+s.module,P.equal(starts.map(m=>m[3]),own.map(d=>d.name)));
  check("subject.no_bypass."+s.module,!/^\s*(?:axiom|opaque)\s|sorry|admit|native_decide|unsafe|extern/.test(remote.raw));
 }
 const all=[...a.own_declarations,...a.retained_defining_contracts];
 const names=new Set;
 for(const d of all){
  const key=d.module+"."+d.name,s=sources.get(d.module);
  check("declaration.unique."+key,!names.has(key));names.add(key);
  check("declaration.source."+key,!!s&&P.equal(s.source,d.source));
  check("declaration.whole_occurrence."+key,!!s&&s.full_source.includes(d.full_declaration));
  check("declaration.offset."+key,!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  check("declaration.type_prefix."+key,d.full_declaration.startsWith(d.full_type));
  pin("declaration.identity."+key,d.full_declaration,d.declaration_identity);
 }
 const inv=input.inverse.parsed;
 pin("inverse",input.inverse.raw,a.whole_addition_inverse.pin);
 check("inverse.embedded",P.equal(inv,a.whole_addition_inverse.body));
 check("inverse.two_new_files",inv.operations.length===2&&Array.isArray(inv.existing_sources_changed)&&inv.existing_sources_changed.length===0);
 for(const [i,op] of inv.operations.entries()){
  const s=a.subjects[i];
  check("inverse.forward."+i,op.operation==="ADD_NEW_FILE"&&op.before===null&&op.after===s.full_source&&P.equal(op.after_identity,s.source));
  check("inverse.reverse."+i,op.reverse.operation==="DELETE_NEW_FILE"&&P.equal(op.reverse.only_if_identity,s.source)&&op.reverse.restored_value===null);
  check("inverse.path."+i,op.path===s.module.replaceAll(".","/")+".lean");
 }
 pin("inverse.partial",inv.partial.full_source,inv.partial.identity);
 check("partial.prefix_preserved",a.subjects[1].full_source.startsWith(inv.partial.full_source.split("#print axioms")[0]));
 const sdk=new Set(a.current_boundary.sdk_modules),expected=[];
 check("sdk.exact",P.equal([...sdk].sort(),["Lean","Std"]));
 const registry=new Map(input.registry.parsed.map(x=>[x.module,x]));
 const consumed=new Set(input.ledger.parsed.consumed_source_ids);
 const dispositions=new Map(input.record.parsed.dispositions.map(x=>[x.module,x]));
 const ownPins=new Set(a.subjects.map(s=>s.source.git_blob));
 for(const n of a.current_boundary.nodes){
  for(const imp of n.imports){
   const kind=imp.startsWith("P196.")?"project":"sdk";
   expected.push({from:n.module,to:imp,kind});
   check("import.resolved."+n.module+"->"+imp,kind==="project"?nodes.has(imp):sdk.has(imp));
  }
  if(n.status==="ACCEPTED1053_RESTORE_ONLY"){
   const r=registry.get(n.module);
   check("accepted.source."+n.module,!!r&&P.equal(r.source,n.source));
   check("accepted.imports."+n.module,!!r&&P.equal(r.imports,n.imports));
   check("accepted.object."+n.module,!!r&&P.equal(r.object,n.current_authority?.object));
  }else if(n.status==="CONSUMED_COMPLETE_REJECTED"||n.status==="EXPLICIT_UNINVOKED"){
   const d=dispositions.get(n.module);
   check("disposition.identity."+n.module,!!d&&P.equal(d.source,n.source));
   check("disposition.status."+n.module,d?.classification===n.status);
   check("disposition.consume."+n.module,consumed.has(n.source.git_blob)===(n.status==="CONSUMED_COMPLETE_REJECTED"));
  }else{
   check("fresh.not_consumed."+n.module,!consumed.has(n.source.git_blob));
   check("fresh.not_accepted."+n.module,registry.get(n.module)?.source.git_blob!==n.source.git_blob);
  }
 }
 const key=e=>e.kind+"|"+e.from+"|"+e.to;
 check("edges.exact",P.equal(expected.map(key).sort(),a.current_boundary.edges.map(key).sort()));
 check("edges.unique",new Set(a.current_boundary.edges.map(key)).size===a.current_boundary.edges.length);
 check("edges.project_count",expected.filter(e=>e.kind==="project").length===a.counts.project_edges);
 check("edges.sdk_count",expected.filter(e=>e.kind==="sdk").length===a.counts.sdk_edges);
 const seen=new Set(),visiting=new Set(),cycles=[];
 function visit(m){if(visiting.has(m)){cycles.push(m);return;}if(seen.has(m))return;visiting.add(m);for(const imp of nodes.get(m)?.imports||[])if(nodes.has(imp))visit(imp);visiting.delete(m);seen.add(m);}
 for(const s of a.subjects)visit(s.module);
 check("graph.reachable_exact",seen.size===nodes.size&&[...nodes.keys()].every(k=>seen.has(k)));
 check("graph.acyclic",cycles.length===0&&a.current_boundary.cycles.length===0);
 check("graph.no_missing",a.current_boundary.missing.length===0);
 const topo=new Map(a.current_boundary.topological_modules.map((m,i)=>[m,i]));
 check("graph.topology_nodes",topo.size===nodes.size&&[...nodes.keys()].every(k=>topo.has(k)));
 for(const e of expected.filter(e=>e.kind==="project"))check("topology."+e.from+"->"+e.to,topo.get(e.to)<topo.get(e.from));
 for(const alias of a.direct_private_helper_bindings){
  const b=sources.get(alias.binding_module),t=sources.get(alias.target_module),u=sources.get(alias.use_module);
  check("alias.binding."+alias.alias,!!b&&P.equal(b.source,alias.binding_source)&&b.full_source.includes(alias.full_binding));
  check("alias.target."+alias.alias,!!t&&P.equal(t.source,alias.target_source)&&t.full_source.includes(alias.target_declaration.full_declaration));
  check("alias.use."+alias.alias,!!u&&P.equal(u.source,alias.use_source)&&u.full_source.includes(alias.local_declaration.full_declaration));
  for(const route of [alias.import_route,alias.target_import_route])for(let i=1;i<route.length;i++)check("alias.route."+alias.alias+"."+route[i-1]+"->"+route[i],nodes.get(route[i-1])?.imports.includes(route[i]));
  check("alias.private_target."+alias.alias,alias.target_declaration.visibility==="private"&&alias.full_binding.includes("Lean.mkPrivateNameCore"));
 }
 check("witnesses.same105",a.witnesses.count===105&&a.witnesses.prior.length===105&&P.equal(a.witnesses.prior,a.witnesses.current));
 check("witnesses.three_nat",P.equal(a.witnesses.new_nat,["p69","p70","p71"]));
 check("witnesses.three_bits",P.equal(a.witnesses.new_bits,["K69","K70","K71"]));
 check("witnesses.same_actual_positions",P.equal(a.witnesses.fresh_coordinates,[{s:69,n:6,k:7,r:7},{s:70,n:6,k:7,r:7},{s:71,n:6,k:7,r:7}]));
 check("witnesses.unconditional",a.witnesses.new_conditional===false&&a.witnesses.old_p72_retained===true);
 check("public.original_caller",a.caller.extra_public_premises===0&&a.subjects[1].full_source.includes(a.caller.unchanged_assumptions));
 check("public.source5_retained",a.subjects[1].full_source.includes("(Q rows base 69).getD 6 0=5 ∨ (Q rows base 69).getD 6 0=6"));
 for(const [k,n] of Object.entries({own:all.length-a.retained_defining_contracts.length,retained:a.retained_defining_contracts.length,whole:sources.size,nodes:nodes.size,audits:a.subjects.reduce((z,s)=>z+s.audits.length,0),aliases:a.direct_private_helper_bindings.length}))check("count."+k,a.counts[k]===n);
 for(const [key,artifact] of [["registry",input.registry],["consumption",input.ledger],["original60_record",input.record],["original60_adoption",input.adoption]])check("baseline."+key,P.equal(a.current_boundary[key],artifact.identity));
 const hold=a.current_boundary.nodes.filter(n=>n.status==="CONSUMED_COMPLETE_REJECTED").map(n=>n.current_authority.index).sort((x,y)=>x-y);
 check("holds.exact",P.equal(hold,[18,21,45]));
 check("execution.none",Object.values(a.execution).every(v=>v===false));

 for(const extent of a.retained_comment_extent_qualification){
  const d=a.retained_defining_contracts.find(x=>x.module===extent.module&&x.name===extent.name);
  const s=sources.get(extent.module);
  check("comment.short."+extent.module+"."+extent.name,!!d&&P.equal(d.declaration_identity,extent.short));
  let longRaw="";
  if(d&&s){
   const start=d.source_start_utf16,target=extent.long.bytes;
   let lo=d.full_declaration.length,hi=Math.min(s.full_source.length-start,target);
   while(lo<=hi){const mid=Math.floor((lo+hi)/2),candidate=s.full_source.slice(start,start+mid),len=P.textPin(candidate).bytes;if(len===target){longRaw=candidate;break;}if(len<target)lo=mid+1;else hi=mid-1;}
  }
  const id=P.textPin(longRaw);
  check("comment.long_identity."+extent.module+"."+extent.name,id.git_blob===extent.long.git_blob&&id.bytes===extent.long.bytes&&id.sha256===extent.long.sha256);
  const tail=d?longRaw.slice(d.full_declaration.trimEnd().length).trim():"";
  check("comment.only_documentation."+extent.module+"."+extent.name,!!d&&longRaw.startsWith(d.full_declaration.trimEnd())&&/^\/-(?:-|!)[\s\S]*-\/$/.test(tail));
 }
 const profile=a.own_declarations.find(d=>d.module===a.subjects[1].module&&d.name==="OriginalProfile");
 const binderText=profile.full_type.slice(profile.full_type.indexOf("(m y v z"));
 const bindings=[...binderText.matchAll(/\(([^():]+)\s*:\s*(Fin 19|Fin 2|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2]})));
 check("original105.literal_binders",P.equal(bindings,a.witnesses.current));
 const actual=a.subjects[1].full_source;
 for(const match of actual.matchAll(/obtain ⟨([^⟩]+),(old|profile)⟩ :=/g)){
  const names=match[1].split(",").map(x=>x.trim());
  check("original105.unpack."+match.index,P.equal(names,a.witnesses.current.map(x=>x.name)));
 }
 for(const d of a.own_declarations.filter(d=>d.name.startsWith("caps_phase57_"))){
  const pos=d.full_type.indexOf(a.caller.unchanged_assumptions);
  check("public.no_extra_assumption."+d.name,pos>=0&&d.full_type.slice(pos+a.caller.unchanged_assumptions.length).startsWith(" :"));
 }
 return {schema:"P196_FIVE_SIX_INDEPENDENT_STATIC_CHECKS_V1",scope:"Text, JSON, exact identities, structural import graph, declarations, inverse and canonical statuses only. No mathematical classifier or reviewed code execution.",checks,summary:{checks:checks.length,findings:checks.filter(c=>!c.ok).length},findings:checks.filter(c=>!c.ok)};
}
