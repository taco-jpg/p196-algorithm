function futurePeerChecks(input,hash) {
 const {api:A,parent:P,registry:R,ledger:L,record:Rec,selection:S,addInv:Add,completion:Cmp,pureInv:Pi}=input;
 const C=[],add=(id,pass,detail)=>{const r={id,pass:!!pass};if(detail!==undefined)r.detail=detail;C.push(r)};
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=p=>({git_blob:p?.git_blob,bytes:p?.bytes,sha256:p?.sha256});
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const W=new Map(A.whole_sources.map(s=>[s.module,s])),nodes=new Map(A.current_boundary.nodes.map(n=>[n.module,n])),reg=new Map(R.map(r=>[r.module,r])),sel=new Map(S.subjects.map(s=>[s.module,s]));
 const consumed=new Set(L.consumed_source_ids),own=new Set(A.subjects.map(s=>s.module)),parentOwn=new Set(P.subjects.map(s=>s.module));
 add("counts.own",A.subjects.length===2);add("counts.whole",W.size===56&&A.whole_sources.length===56);add("counts.nodes",nodes.size===582);
 add("counts.declarations",A.own_declarations.length===36&&A.retained_defining_contracts.length===779&&A.selected_defining_contracts.length===34);
 add("counts.audits",A.ordered_audits.length===22);add("counts.registry",R.length===1053&&reg.size===1053);add("counts.consumption",L.count===732&&consumed.size===732);
 add("authority.parent",eq(pin(A.parent.api),pin(input.parentPin)));
 add("authority.registry",eq(pin(A.canonical.registry),pin(input.registryPin)));add("authority.ledger",eq(pin(A.canonical.consumption),pin(input.ledgerPin)));add("authority.record",eq(pin(A.canonical.record),pin(input.recordPin)));
 for(const [i,s]of A.subjects.entries()){
  const raw=i===0?input.pure:input.actual;
  add("own.bytes."+i,raw===s.full_source);add("own.identity."+i,eq(hash(raw),pin(s.source)));add("own.imports."+i,eq(imports(raw),s.imports));
  add("own.options."+i,eq(raw.match(/^set_option .+$/gm)||[],s.options));
  add("own.namespace."+i,raw.includes("namespace "+s.namespace+"\n")&&raw.trimEnd().endsWith("end "+s.namespace));
  add("own.audits."+i,eq(raw.match(/^#print axioms .+$/gm)||[],s.audits.map(a=>a.command)));
  add("own.audit_order."+i,eq(A.ordered_audits.filter(a=>a.module===s.module).map(a=>a.command),s.audits.map(a=>a.command)));
  add("own.unselected."+i,!sel.has(s.module));add("own.unconsumed."+i,!consumed.has(s.source.git_blob));add("own.notaccepted."+i,!reg.has(s.module));
  add("own.no_holes."+i,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/^#print axioms.*$/gm,"")));
  add("own.path."+i,s.relative_source===s.module.replaceAll(".","/")+".lean");
 }
 for(const s of A.whole_sources){
  add("whole.identity."+s.module,eq(hash(s.full_source),pin(s.source)));add("whole.imports."+s.module,eq(imports(s.full_source),s.imports));
  const n=nodes.get(s.module);
  if(n){add("whole.graph_pin."+s.module,eq(pin(n.source),pin(s.source)));add("whole.graph_imports."+s.module,eq(n.imports,s.imports));}
  else add("whole.context_only."+s.module,s.scope==="SUPPORTING_CONTEXT_ONLY_NOT_RUNTIME_IMPORT");
 }
 for(const s of P.whole_sources){
  const w=W.get(s.module);add("parent.whole_present."+s.module,!!w);if(w){add("parent.whole_unchanged."+s.module,s.full_source===w.full_source);add("parent.whole_pin."+s.module,eq(pin(s.source),pin(w.source)));}
 }
 for(const [kind,rows]of [["own",A.own_declarations],["retained",A.retained_defining_contracts],["selected",A.selected_defining_contracts]]){
  const seen=new Set();
  for(const [i,d]of rows.entries()){
   const w=W.get(d.module),id=kind+"."+i+"."+d.name;add("decl.source_exists."+id,!!w);if(!w)continue;
   add("decl.source_pin."+id,eq(pin(d.source),pin(w.source)));add("decl.nonempty."+id,!!d.full_type&&!!d.full_declaration);
   add("decl.slice."+id,w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
   add("decl.type_prefix."+id,d.full_declaration.startsWith(d.full_type));add("decl.hash."+id,eq(hash(d.full_declaration),pin(d.declaration_identity)));
   add("decl.private."+id,(d.visibility==="private")===/^(?:@\[[^\n]+\]\s*)?private\s/.test(d.full_declaration));
   const m=d.full_declaration.match(/^(?:@\[[^\n]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)?(def|theorem|lemma|abbrev|structure|inductive|instance)\s+([^\s(:]+)/);
   add("decl.named_header."+id,!!m&&m[1]===d.kind&&m[2]===d.name);
   const k=d.module+"#"+d.qualified_name;add("decl.unique."+id,!seen.has(k));seen.add(k);
  }
 }
 const categories={accepted:0,selected61:0,parent_outside61:0,own_outside61:0};
 for(const n of nodes.values()){
  const r=reg.get(n.module),s=sel.get(n.module),id=n.module;
  add("node.import_unique."+id,new Set(n.imports).size===n.imports.length);
  if(r){
   categories.accepted++;add("node.accepted_label."+id,n.status==="ACCEPTED1053_RESTORE_ONLY");
   add("node.accepted_source."+id,eq(pin(n.source),pin(r.source)));add("node.accepted_imports."+id,eq(n.imports,r.imports));
   add("node.accepted_object."+id,Number.isInteger(r.object?.bytes)&&r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.object?.sha256||""));
   add("node.accepted_destination."+id,r.destination===id.replaceAll(".","/")+".olean");
  }else if(s){
   categories.selected61++;add("node.selected_source."+id,eq(pin(n.source),pin(s.source)));add("node.selected_imports."+id,eq(n.imports,s.imports));
   add("node.selected_unconsumed."+id,!consumed.has(n.source.git_blob));
   if(n.status==="ORIGINAL60_EXPLICIT_UNINVOKED_PENDING_NATIVE61"){
    const d=Rec.dispositions.find(x=>x.module===id&&x.source.git_blob===n.source.git_blob);add("node.original60_explicit_uninvoked."+id,!!d&&d.classification==="EXPLICIT_UNINVOKED"&&d.invocations===0);
   }
   if(n.status==="FRESH_MEASURED_REPAIR_SOURCE_ONLY_UNINVOKED")add("node.repair_baseline_consumed."+id,s.partition==="measured_repair"&&consumed.has(s.original_source.git_blob));
  }else{
   const isOwn=own.has(id);if(isOwn)categories.own_outside61++;else categories.parent_outside61++;
   add("node.outside_authority."+id,isOwn||parentOwn.has(id));add("node.outside_unconsumed."+id,!consumed.has(n.source.git_blob));
   add("node.outside_status."+id,n.status===(isOwn?"OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE61_76":"PARENT_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE61_76"));
  }
 }
 add("node.current_categories",eq(categories,{accepted:535,selected61:43,parent_outside61:2,own_outside61:2}));
 const expected=[...nodes.values()].flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"PROJECT":"OFFICIAL_SDK"})));
 const sort=x=>x.map(e=>JSON.stringify(e)).sort();add("graph.exact_edges",eq(sort(expected),sort(A.current_boundary.edges)));
 add("graph.unique_edges",new Set(sort(expected)).size===expected.length);
 const order=new Map(A.current_boundary.topological_modules.map((n,i)=>[n,i]));add("graph.topological_count",order.size===582&&A.current_boundary.topological_modules.length===582);
 for(const e of A.current_boundary.edges){
  add("edge.from."+e.from+"."+e.to,nodes.has(e.from));
  if(e.kind==="PROJECT"){add("edge.target."+e.from+"."+e.to,nodes.has(e.to));add("edge.order."+e.from+"."+e.to,order.get(e.to)<order.get(e.from));}
  else {add("edge.sdk_kind."+e.from+"."+e.to,e.kind==="OFFICIAL_SDK");add("edge.sdk."+e.from+"."+e.to,["Std","Lean"].includes(e.to));}
 }
 const reached=new Set();function walk(m){if(!nodes.has(m)||reached.has(m))return;reached.add(m);nodes.get(m).imports.forEach(walk)}A.subjects.forEach(s=>walk(s.module));
 add("graph.reachable",reached.size===582);add("graph.no_missing_cycles",A.current_boundary.missing.length===0&&A.current_boundary.cycles.length===0);
 for(const n of P.current_boundary.nodes){const m=nodes.get(n.module);add("parent.graph_source."+n.module,!!m&&eq(pin(n.source),pin(m.source)));add("parent.graph_imports."+n.module,!!m&&eq(n.imports,m.imports));}
 for(const b of A.direct_private_helper_bindings){
  const id=b.alias,bs=W.get(b.binding_module),ts=W.get(b.target_module),us=W.get(b.use_module);
  add("alias.binding_pin."+id,!!bs&&eq(pin(bs.source),pin(b.binding_source)));add("alias.target_pin."+id,!!ts&&eq(pin(ts.source),pin(b.target_source)));add("alias.use_pin."+id,!!us&&eq(pin(us.source),pin(b.use_source)));
  add("alias.binding_body."+id,!!bs&&bs.full_source.includes(b.full_binding));add("alias.target_body."+id,!!ts&&ts.full_source.includes(b.target_declaration.full_declaration));
  add("alias.private_target."+id,b.target_declaration.visibility==="private");add("alias.local_body."+id,!!us&&us.full_source.includes(b.local_declaration.full_declaration));
  add("alias.module_name."+id,b.full_binding.includes("`"+b.target_module));add("alias.target_name."+id,b.full_binding.includes("`"+b.target_qualified_name));add("alias.local_reference."+id,b.local_declaration.full_declaration.includes(":= "+id));
  for(const[ri,path]of[b.import_route,b.target_import_route].entries())for(let j=0;j+1<path.length;j++)add("alias.route."+id+"."+ri+"."+j,nodes.get(path[j])?.imports.includes(path[j+1]));
 }
 for(const [i,r]of A.same_early_binding.route.entries()){
  const w=W.get(r.module),d=A.retained_defining_contracts.find(d=>d.module===r.module&&d.name==="OriginalProfile");
  add("early.route_pin."+i,!!w&&eq(pin(w.source),pin(r.source)));
  add("early.route_field."+i,!!d&&d.full_declaration.includes("  prior : "+r.target_namespace.replace(/^W20ScalarT240\./,"")+".OriginalProfile"));
  add("early.same_coordinate_names."+i,!!d&&d.full_declaration.includes("p2")&&d.full_declaration.includes("z0 y1 J0 J1 J2 J3 J4 A0 A1"));
 }
 const actual=input.actual;
 add("early.exact_projection",actual.includes(A.same_early_binding.expression));
 add("early.eleven_projections",(A.same_early_binding.expression.match(/\.prior/g)||[]).length===11&&A.same_early_binding.expression.endsWith(".fifth"));
 const bottom=A.selected_defining_contracts.find(d=>d.module.endsWith("Terminal0SixOneFifthActual")&&d.name==="OriginalProfile");
 add("early.wrapped_base_and_bits",bottom.full_declaration.includes("fifth : ActualProfile width rows (nextBase base) p2 z0 y1 J0 J1 J2 J3 J4 A0 A1"));
 for(const inv of [Cmp,Pi]){
  const id=inv.schema;add("inverse.before_hash."+id,eq(hash(inv.full_before),pin(inv.before)));add("inverse.after_hash."+id,eq(hash(inv.full_after),pin(inv.after)));
  add("inverse.current_source."+id,inv.full_after===(inv===Cmp?actual:input.pure));
 }
 let t=Cmp.full_before;
 for(const[i,o]of Cmp.operations.entries()){add("completion.anchor_unique."+i,t.split(o.anchor).length===2);add("completion.insert_before_kind."+i,o.kind==="insert_before");t=t.replace(o.anchor,o.text+o.anchor);}
 add("completion.forward",t===Cmp.full_after);
 for(const[i,o]of Cmp.reverse.entries()){add("completion.remove_count."+i,t.split(o.text).length-1===o.occurrences);t=t.replace(o.text,"");}
 add("completion.reverse",t===Cmp.full_before);
 t=Pi.full_before;for(const[i,o]of Pi.operations.entries()){add("pure.normalization_count."+i,t.split(o.before).length-1===o.occurrences);t=t.replace(o.before,o.after)}add("pure.forward",t===Pi.full_after);
 for(const[i,o]of Pi.reverse_operations.entries()){add("pure.reverse_count."+i,t.split(o.before).length-1===o.occurrences);t=t.replace(o.before,o.after)}add("pure.reverse",t===Pi.full_before);
 add("addition.two_new_files",Add.files.length===2&&Add.reverse.length===2);
 for(const[i,x]of Add.files.entries()){
  const s=A.subjects[i];add("addition.no_old_file."+i,x.before===null);add("addition.after_pin."+i,eq(pin(x.after),pin(s.source)));add("addition.whole_body."+i,x.full_after===s.full_source);add("addition.reverse."+i,Add.reverse[i].operation==="remove_new_file"&&Add.reverse[i].path===x.path&&eq(pin(Add.reverse[i].exact_source),pin(s.source)));
 }
 for(const a of A.ordered_audits){
  const d=A.own_declarations.find(d=>d.module===a.module&&d.name===a.name);
  add("audit.public."+a.module+"."+a.index,!!d&&d.visibility==="public");
  add("audit.expected_name."+a.module+"."+a.index,!!d&&a.expected_printed_name===d.qualified_name);
 }
 const header=d=>d.slice(d.indexOf("(width"),d.indexOf(" : Prop where"));
 const curr=A.own_declarations.find(d=>d.name==="OriginalProfile"),prior=A.selected_defining_contracts.find(d=>d.module.endsWith("SevenNinthActual")&&d.name==="OriginalProfile");
 add("caller.original_profile_binders",header(curr.full_declaration)===header(prior.full_declaration));
 const vars=[...header(curr.full_declaration).matchAll(/\(([^():]+)\s*:\s*(?:Fin 19|Fin 2|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).filter(x=>!["width","base"].includes(x));
 add("caller105",vars.length===105);add("caller.metadata105",A.original_caller.parameter_count===105);
 const name="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_future_profile",ownCaller=A.own_declarations.find(d=>d.name===name),parentCaller=A.selected_defining_contracts.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_profile");
 add("caller.inherited_profile_contract",parentCaller.full_type===A.original_caller.profile_contract);
 add("caller.new_profile_contract_same_binders",ownCaller.full_type.replace("theorem "+name,"theorem "+parentCaller.name)===A.original_caller.profile_contract);
 const assumptions=s=>s.slice(s.indexOf("\n"),s.indexOf("\n    ∃"));add("caller.original_assumptions",assumptions(ownCaller.full_type)===assumptions(parentCaller.full_type));
 const cutStrings=["I78.val=H rows base 78 6","I79.val=H rows base 79 6","K0.val=H rows (nextBase base) 0 6","L1.val=H rows (nextBase base) 1 5","early.A1cut.symm.trans early_fields.2.2","old.prior.prior.prior.dcut.trans rec79","old.future.future_columns six","futurecol.prior early v7"];
 cutStrings.forEach((s,i)=>add("caller.exact_cut_join."+i,actual.includes(s)));
 const failures=C.filter(x=>!x.pass);return{schema:"P196_SOURCE7_FUTURE_INDEPENDENT_STATIC_CHECKS_V1",checks:C,count:C.length,failures,failure_count:failures.length,current_categories:categories,qualification:"Static source, identity, declaration, import, inverse, status, and caller-text checks only. No target code, Lean, finite certificate, provider, controller or guard execution."};
}
