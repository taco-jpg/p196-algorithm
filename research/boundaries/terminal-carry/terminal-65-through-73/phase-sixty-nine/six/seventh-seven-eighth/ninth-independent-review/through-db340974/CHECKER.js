function source7IndependentChecks(input,hash) {
 const {api:A,index:I,pure,actual,registry:R,ledger:L,record:Rec,selection:S,naming:N}=input;
 const checks=[],failures=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=p=>({git_blob:p?.git_blob,bytes:p?.bytes,sha256:p?.sha256});
 const add=(id,pass,detail)=>{const row={id,pass:!!pass};if(detail!==undefined)row.detail=detail;checks.push(row);if(!pass)failures.push(row)};
 const imports=raw=>[...raw.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const ident=x=>/^[0-9a-f]{40}$/.test(x?.git_blob||"")&&Number.isInteger(x?.bytes)&&x.bytes>=0&&/^[0-9a-f]{64}$/.test(x?.sha256||"");
 const W=new Map(A.whole_sources.map(x=>[x.module,x]));
 const nodes=new Map(A.current_boundary.nodes.map(x=>[x.module,x]));
 const reg=new Map(R.map(x=>[x.module,x]));
 const sel=new Map(S.subjects.map(x=>[x.module,x]));
 const consumed=new Set(L.consumed_source_ids);
 add("counts.registry",R.length===1053);add("counts.registry_unique",reg.size===1053);
 add("counts.ledger",L.count===732&&consumed.size===732&&L.consumed_source_ids.length===732);
 add("counts.own",A.subjects.length===2);add("counts.whole",W.size===50&&A.whole_sources.length===50);
 add("counts.declarations",A.own_declarations.length===40&&A.retained_defining_contracts.length===715&&A.selected_defining_contracts.length===23);
 add("counts.graph",nodes.size===580&&A.current_boundary.nodes.length===580);add("counts.audits",A.ordered_audits.length===25);
 add("canonical.registry",eq(pin(A.canonical.registry),pin(input.registryPin)));
 add("canonical.ledger",eq(pin(A.canonical.consumption),pin(input.ledgerPin)));
 add("canonical.record",eq(pin(A.canonical.record),pin(input.recordPin)));
 for(let i=0;i<A.subjects.length;i++) {
  const s=A.subjects[i],raw=i===0?pure:actual;
  add("own.remote_body."+i,s.full_source===raw);add("own.hash."+i,eq(hash(raw),pin(s.source)));
  add("own.imports."+i,eq(imports(raw),s.imports));
  add("own.options."+i,eq(raw.match(/^set_option .+$/gm)||[],s.options));
  add("own.namespace."+i,raw.includes("namespace "+s.namespace+"\n")&&raw.trimEnd().endsWith("end "+s.namespace));
  add("own.literal_audits."+i,eq(raw.match(/^#print axioms .+$/gm)||[],s.audits.map(x=>x.command)));
  add("own.ordered_audits."+i,eq(A.ordered_audits.filter(x=>x.source_index===i).map(x=>x.command),s.audits.map(x=>x.command)));
  add("own.status."+i,s.status==="OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE61");
  add("own.not_selected."+i,!sel.has(s.module));add("own.not_consumed."+i,!consumed.has(s.source.git_blob));
  add("own.relative_path."+i,s.relative_source===s.module.replaceAll(".","/")+".lean");
  add("own.no_holes."+i,!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(raw.replace(/^#print axioms.*$/gm,"")));
 }
 for(const s of A.whole_sources) {
  add("whole.hash."+s.module,eq(hash(s.full_source),pin(s.source)));
  add("whole.imports."+s.module,eq(imports(s.full_source),s.imports));add("whole.nonempty."+s.module,s.full_source.length>0);
  const n=nodes.get(s.module);
  add("whole.scope."+s.module,n?s.scope==="CURRENT_IMPORT_CONE":s.scope==="SUPPORTING_CONTEXT_ONLY_NOT_RUNTIME_IMPORT");
  if(n){add("whole.current_source."+s.module,eq(pin(s.source),pin(n.source)));add("whole.current_imports."+s.module,eq(s.imports,n.imports));}
 }
 for(const [label,rows] of [["own",A.own_declarations],["retained",A.retained_defining_contracts],["selected",A.selected_defining_contracts]]) {
  const seen=new Set();
  for(let i=0;i<rows.length;i++){
   const d=rows[i],s=W.get(d.module),id=label+"."+i+"."+d.name;
   add("decl.present."+id,!!s);if(!s)continue;
   add("decl.nonempty."+id,typeof d.full_type==="string"&&d.full_type.length>0&&typeof d.full_declaration==="string"&&d.full_declaration.length>0);
   add("decl.source."+id,eq(pin(d.source),pin(s.source)));
   add("decl.slice."+id,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
   add("decl.type_prefix."+id,d.full_declaration.startsWith(d.full_type));
   add("decl.identity."+id,eq(hash(d.full_declaration),pin(d.declaration_identity)));
   add("decl.visibility."+id,(d.visibility==="private")===/^(?:@\[[^\n]+\]\s*)?private\s/.test(d.full_declaration));
   const match=d.full_declaration.match(/^(?:@\[[^\n]+\]\s*)?(?:(private|protected|noncomputable)\s+)?(def|theorem|lemma|abbrev|structure|inductive|instance)\s+([^\s(:]+)/);
   add("decl.named_header."+id,!!match&&match[2]===d.kind&&match[3]===d.name);
   const key=d.module+"#"+d.qualified_name;add("decl.unique."+id,!seen.has(key));seen.add(key);
  }
 }
 const edges=A.current_boundary.edges,expected=[],statusCounts={};
 for(const n of nodes.values()) {
  const id=n.module,r=reg.get(id),s=sel.get(id);statusCounts[n.status]=(statusCounts[n.status]||0)+1;
  add("node.source_pin."+id,ident(n.source));add("node.import_unique."+id,new Set(n.imports).size===n.imports.length);
  n.imports.forEach(to=>expected.push({from:id,to,kind:to.startsWith("P196.")?"project":"sdk"}));
  if(n.status==="ACCEPTED1053_RESTORE_ONLY"){
   add("node.accepted_exists."+id,!!r);
   if(r){add("node.accepted_source."+id,eq(pin(n.source),pin(r.source)));
    add("node.accepted_imports."+id,eq(n.imports,r.imports));
    add("node.accepted_object."+id,Number.isInteger(r.object?.bytes)&&r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.object?.sha256||""));add("node.accepted_destination."+id,r.destination===id.replaceAll(".","/")+".olean");}
  } else if(n.status==="OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE61"){
   add("node.own_absent_registry."+id,!r);add("node.own_absent_selection."+id,!s);add("node.own_unconsumed."+id,!consumed.has(n.source.git_blob));
  } else {
   add("node.pending_selected."+id,!!s);add("node.pending_unconsumed."+id,!consumed.has(n.source.git_blob));add("node.pending_not_accepted."+id,!r);
   if(s){
    add("node.selected_source."+id,eq(pin(s.source),pin(n.source)));add("node.selected_imports."+id,eq(s.imports,n.imports));
    if(n.status==="ORIGINAL60_EXPLICIT_UNINVOKED_PENDING_NATIVE61"){
      const d=Rec.dispositions.find(x=>x.module===id&&x.source.git_blob===n.source.git_blob);
      add("node.original60_uninvoked."+id,!!d&&d.classification==="EXPLICIT_UNINVOKED"&&d.invocations===0);
    }
    if(n.status==="FRESH_MEASURED_REPAIR_SOURCE_ONLY_UNINVOKED")add("node.current_repair."+id,s.partition==="measured_repair"&&consumed.has(s.original_source.git_blob));
   }
  }
 }
 add("graph.status_counts",eq(statusCounts,A.current_boundary.counts.statuses));
 const sortEdges=x=>x.map(z=>JSON.stringify(z)).sort();
 add("graph.all_import_edges",eq(sortEdges(expected),sortEdges(edges)));add("graph.edge_unique",new Set(sortEdges(edges)).size===edges.length);
 add("graph.sdk_modules",eq([...new Set(expected.filter(x=>x.kind==="sdk").map(x=>x.to))].sort(),[...A.current_boundary.sdk_modules].sort()));
 const topo=A.current_boundary.topological_modules,positions=new Map(topo.map((m,i)=>[m,i]));
 add("graph.topological_count",topo.length===nodes.size&&positions.size===nodes.size);
 for(const e of edges){
  add("edge.from."+e.from+"."+e.to,nodes.has(e.from));
  if(e.kind==="project"){add("edge.to."+e.from+"."+e.to,nodes.has(e.to));add("edge.topological."+e.from+"."+e.to,positions.get(e.to)<positions.get(e.from));}
  else add("edge.sdk."+e.from+"."+e.to,["Std","Lean"].includes(e.to));
 }
 const reached=new Set();function visit(m){if(reached.has(m)||!nodes.has(m))return;reached.add(m);nodes.get(m).imports.forEach(visit);}
 A.subjects.forEach(s=>visit(s.module));add("graph.complete_reachability",reached.size===nodes.size);
 add("graph.missing_cycles",A.current_boundary.missing.length===0&&A.current_boundary.cycles.length===0);
 const ov=A.current_binding_overlay.complete;
 for(const n of ov.nodes) {
   const target=nodes.get(n.module);
   add("overlay.node."+n.module,!!target&&eq(pin(target.source),pin(n.source))&&target.status===n.status);
 }
 for(const b of A.direct_private_helper_bindings){
  const id=b.alias,bs=W.get(b.binding_module),ts=W.get(b.target_module),us=W.get(b.use_module);
  add("alias.binding_source."+id,!!bs&&eq(pin(bs.source),pin(b.binding_source)));
  add("alias.target_source."+id,!!ts&&eq(pin(ts.source),pin(b.target_source)));
  add("alias.use_source."+id,!!us&&eq(pin(us.source),pin(b.use_source)));
  add("alias.binding_text."+id,!!bs&&bs.full_source.includes(b.full_binding));
  add("alias.private_target."+id,b.target_declaration.visibility==="private");
  add("alias.target_text."+id,!!ts&&ts.full_source.slice(b.target_declaration.source_start_utf16,b.target_declaration.source_start_utf16+b.target_declaration.full_declaration.length)===b.target_declaration.full_declaration);
  add("alias.local_text."+id,!!us&&us.full_source.includes(b.local_declaration.full_declaration));
  add("alias.exact_definition_module."+id,b.full_binding.includes("`"+b.target_module));
  add("alias.exact_qualified_target."+id,b.full_binding.includes("`"+b.target_qualified_name));
  add("alias.local_binding."+id,b.local_declaration.full_declaration.includes(":= "+id));
  for(const [ri,route] of [b.import_route,b.target_import_route].entries()){
    for(let j=0;j+1<route.length;j++)add("alias.route."+id+"."+ri+"."+j,nodes.get(route[j])?.imports.includes(route[j+1]));
  }
 }
 const inv=A.preservation.complete_inverse;
 add("inverse.one_operation",inv.operations.length===1);add("inverse.before_hash",eq(hash(inv.full_before),pin(inv.old)));
 add("inverse.after_hash",eq(hash(inv.full_after),pin(inv.current)));add("inverse.after_source",inv.full_after===actual);
 let changed=inv.full_before;
 for(const [i,o]of inv.operations.entries()){
  add("inverse.forward_slice."+i,changed.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);
  changed=changed.slice(0,o.offset_utf16)+o.after+changed.slice(o.offset_utf16+o.before.length);
 }add("inverse.full_forward",changed===actual);
 for(const [i,o]of [...inv.operations].reverse().entries()){
  add("inverse.reverse_slice."+i,changed.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);
  changed=changed.slice(0,o.offset_utf16)+o.before+changed.slice(o.offset_utf16+o.after.length);
 }add("inverse.full_reverse",changed===inv.full_before);
 add("inverse.partial_prefix",actual.slice(0,inv.operations[0].offset_utf16)===inv.full_before.slice(0,inv.operations[0].offset_utf16));
 add("inverse.pure_unchanged",eq(pin(inv.pure_unchanged),pin(A.subjects[0].source)));
 for(const s of A.subjects){
  const naming=N.subjects.find(x=>x.module===s.module);add("audits.naming_present."+s.module,!!naming);if(!naming)continue;
  add("audits.naming_source."+s.module,eq(pin(s.source),pin(naming.source)));
  add("audits.naming_commands."+s.module,eq(naming.audits.map(x=>x.command),s.audits.map(x=>x.command)));
  for(const a of naming.audits){
   const d=A.own_declarations.find(x=>x.module===s.module&&x.name===a.command.slice("#print axioms ".length));
   add("audits.declaration."+s.module+"."+a.index,!!d);if(!d)continue;
   add("audits.visibility."+s.module+"."+a.index,d.visibility===a.visibility);
   add("audits.resolved_name."+s.module+"."+a.index,a.expected_printed_name===(d.visibility==="private"?"_private."+s.module+".0."+d.qualified_name:d.qualified_name));
  }
 }
 add("caller.profile_contract",A.own_declarations.find(x=>x.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_profile").full_type===A.original_caller.profile_contract);
 add("caller.refinement_contract",A.own_declarations.find(x=>x.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_refinement").full_type===A.original_caller.refinement_contract);
 const ownProfile=A.own_declarations.find(x=>x.name==="OriginalProfile").full_declaration;
 const parentProfile=A.selected_defining_contracts.find(x=>x.module.endsWith("NinthAncestryActual")&&x.name==="OriginalProfile").full_declaration;
 const header=d=>d.slice(d.indexOf("(width"),d.indexOf(" : Prop where"));
 add("caller.original_profile_binders",header(ownProfile)===header(parentProfile));
 const vars=[...header(ownProfile).matchAll(/\(([^():]+)\s*:\s*(?:Fin 19|Fin 2|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).filter(x=>!["width","base"].includes(x));
 add("caller.original105_count",vars.length===105,{count:vars.length});
 const parentCaller=A.selected_defining_contracts.find(x=>x.name==="caps_phase57_five_seventeen_four69two_seventh69_six_ninth_profile");
 add("caller.original_assumptions",A.original_caller.profile_contract.slice(A.original_caller.profile_contract.indexOf("\n"),A.original_caller.profile_contract.indexOf("\n    ∃"))===parentCaller.full_type.slice(parentCaller.full_type.indexOf("\n"),parentCaller.full_type.indexOf("\n    ∃")));
 const profileOriginal=A.own_declarations.find(x=>x.name==="profile_original").full_declaration;
 add("caller.same_refined_prior",profileOriginal.includes("K65 K66 old.prior\n"));
 add("caller.retained_old_future",profileOriginal.includes("exact { prior := old, future := future, seven_eight := seven_eight }"));
 add("caller.conditional_three",ownProfile.includes("(Q rows base 69).getD 6 0=6 →")&&ownProfile.includes("(Q rows base 67).getD 7 0=7 →")&&ownProfile.includes("(Q rows base 69).getD 7 0=8 →"));
 return {schema:"P196_SOURCE7_EIGHTH8_INDEPENDENT_STATIC_CHECKS_V1",checks,failures,count:checks.length,failure_count:failures.length,status_counts:statusCounts,current_overlay_counts:{accepted:535,selected61_without_outcome:43,own_outside61:2},qualification:"Static text, hash, exact-source, metadata and import checks only; no Lean, source, certificate, provider or controller evaluation."};
}

function source7SupplementalChecks(input){
 const A=input.api,I=input.index,eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),checks=[];
 const add=(id,pass)=>checks.push({id,pass:!!pass});
 add("independent.inverse_remote_embedded",eq(A.preservation.complete_inverse,input.inverse));
 add("independent.overlay_remote_embedded",eq(A.current_binding_overlay.complete,input.historicalOverlay));
 add("independent.index_api",eq(I.api,input.apiPin));
 for(const [name,path,pin] of input.indexBindings)add("independent.index_entry."+name,eq(I.entries.find(x=>x.path===path)?.pin,pin));
 for(const s of A.whole_sources){const b=input.bundle.sources.find(x=>x.module===s.module);if(b)add("independent.selected_whole_body."+s.module,s.full_source===b.full_source);}
 input.exactCutJoins.forEach((s,i)=>add("caller.literal_cut_join."+i,input.actual.includes(s)));
 return checks;
}
