function reviewP72Eighteen(C,H){
 const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x);
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=(name,raw,p)=>{add(name+"_git_format",/^[0-9a-f]{40}$/.test(p.git_blob));add(name+"_bytes",H.utf8ByteLength(raw)===p.bytes);add(name+"_sha256",H.sha256Text(raw)===p.sha256);};
 const A=C.api.parsed,I=C.index.parsed,V=C.addition.parsed,R=C.registry.parsed,L=C.ledger.parsed,N=C.selection.parsed,P=C.parent_api.parsed;
 const sources=new Map(A.whole_sources.map(x=>[x.module,x])),nodes=new Map(A.current_boundary.nodes.map(x=>[x.module,x]));
 const registry=new Map(R.map(x=>[x.module,x])),native=new Map(N.subjects.map(x=>[x.module,x])),parents=new Map(C.parent_inventory.parsed.subjects.map(x=>[x.module,x]));
 const own=new Set(A.subjects.map(x=>x.module));
 const imports=raw=>raw.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const options=raw=>raw.split("\n").filter(x=>/^set_option\s/.test(x));
 const audits=raw=>raw.split("\n").filter(x=>/^#print axioms\s/.test(x));
 for(const [name,x]of Object.entries(C.artifacts)){pin("artifact_"+name,x.raw,x.identity);add("artifact_"+name+"_readback",x.readback===true);}
 add("api_in_index",I.files.some(x=>x.role==="COMPLETE_API"&&eq(x.pin,C.api.identity)));
 add("addition_embedded_exact",eq(A.whole_addition_body,V)&&eq(A.whole_addition_inverse,C.addition.identity));
 add("derivation_embedded_exact",eq(A.derivation_body,C.work.parsed)&&eq(A.derivation,C.work.identity));
 add("source_counts",A.subjects.length===2&&A.whole_sources.length===29&&A.own_declarations.length===33);
 add("contract_counts",A.selected_defining_contracts.length===37&&A.retained_defining_contracts.length===360&&A.direct_private_helper_bindings.length===3);
 add("counts_index",eq(A.counts,I.counts));
 for(const s of A.whole_sources){
  pin(s.module+"_whole",s.full_source,s.source);
  add(s.module+"_imports",eq(imports(s.full_source),s.imports));
  add(s.module+"_boundary_source",eq(nodes.get(s.module)?.source,s.source));
  add(s.module+"_boundary_imports",eq(nodes.get(s.module)?.imports,s.imports));
 }
 for(let i=0;i<A.subjects.length;i++){
  const s=A.subjects[i],remote=C.own[i];
  add(s.module+"_remote_identity",eq(s.source,remote.identity));add(s.module+"_remote_source",s.full_source===remote.raw);
  add(s.module+"_index_source",I.files.some(e=>e.path===s.relative_source&&eq(e.pin,s.source)));
  add(s.module+"_ordered_audits",eq(s.audits,audits(s.full_source)));
  add(s.module+"_outside74",!native.has(s.module)&&!registry.has(s.module)&&!L.consumed_source_ids.includes(s.source.git_blob));
  add(s.module+"_no_shortcut",!/\b(sorry|admit|native_decide)\b/.test(s.full_source));
  const declNames=[...s.full_source.matchAll(/^(?:private\s+)?(?:def|abbrev|theorem|structure)\s+([A-Za-z_]\w*)/gm)].map(m=>m[1]);
  add(s.module+"_own_inventory",eq(A.own_declarations.filter(d=>d.module===s.module).map(d=>d.name),declNames));
  add(s.module+"_namespace",s.full_source.includes("namespace W20ScalarT240.Terminal72EighteenSeventhExcluded"));
  add(s.module+"_options",eq(options(s.full_source),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 10000"]));
 }
 add("ordered_audits_21",A.subjects.reduce((n,s)=>n+audits(s.full_source).length,0)===21);
 for(const [group,ds]of Object.entries({own:A.own_declarations,selected:A.selected_defining_contracts,retained:A.retained_defining_contracts}))for(let j=0;j<ds.length;j++){
  const d=ds[j],s=sources.get(d.module),id=group+"_"+j+"_"+d.qualified_name;
  add(id+"_whole_present",!!s);add(id+"_source_identity",!!s&&eq(d.source,s.source));
  add(id+"_full_declaration",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  add(id+"_type_prefix",d.full_declaration.startsWith(d.full_type));
  add(id+"_body_bytes",H.utf8ByteLength(d.full_declaration)===d.declaration_identity.bytes);
  add(id+"_body_sha256",H.sha256Text(d.full_declaration)===d.declaration_identity.sha256);
  add(id+"_visibility",d.visibility==="private"?/^private\s/.test(d.full_declaration):!/^private\s/.test(d.full_declaration));
  if(group==="own"){const cut=d.full_declaration.indexOf(":=");add(id+"_complete_type",d.kind==="structure"?d.full_type.trimEnd()===d.full_declaration.trimEnd():cut>=0&&d.full_type.trimEnd()===d.full_declaration.slice(0,cut).trimEnd());}
 }
 for(const b of A.direct_private_helper_bindings){
  const binding=sources.get(b.binding_module),target=sources.get(b.target_module),use=sources.get(b.use_module);
  add(b.alias+"_binding_source",!!binding&&eq(binding.source,b.binding_source));
  add(b.alias+"_binding_text",!!binding&&binding.full_source.includes(b.full_binding));
  add(b.alias+"_ultimate_source",!!target&&eq(target.source,b.target_source));
  add(b.alias+"_ultimate_declaration",!!target&&target.full_source.includes(b.target_declaration.full_declaration));
  add(b.alias+"_ultimate_private",b.target_declaration.visibility==="private");
  add(b.alias+"_private_module",b.full_binding.includes("\x60"+b.target_module));
  add(b.alias+"_private_name",b.full_binding.includes("\x60"+b.target_qualified_name));
  add(b.alias+"_local_alias",!!use&&use.full_source.includes("private abbrev "+b.local_alias+" := "+b.alias));
  add(b.alias+"_local_source",!!use&&eq(b.use_source,use.source));
  for(const [routeName,route]of [["use",b.import_route],["target",b.target_import_route]])for(let i=0;i+1<route.length;i++)add(b.alias+"_"+routeName+"_route_"+i,nodes.get(route[i])?.imports.includes(route[i+1]));
 }
 const names=A.witnesses.prior.map(x=>x.name),current=A.subjects[1].full_source;
 add("witness105_exact",names.length===105&&eq(A.witnesses.prior,A.witnesses.current)&&eq(A.witnesses.prior,P.witnesses.prior));
 add("witness_names_unique",new Set(names).size===105);
 add("four_nine_full_prior",current.includes("prior : Terminal69NineSeventhFourNineExcluded.OriginalProfile width rows base "+names.join(" ")));
 add("eighteen_coordinates4",eq(A.witnesses.eighteen_conditional_coordinates,["r72","t73","u74next","v75next"]));
 add("eighteen_cuts4",eq(A.witnesses.eighteen_conditional_cuts,[{name:"J72",actual_phase:72,cut:8},{name:"J73",actual_phase:73,cut:7},{name:"J74",actual_phase:74,cut:7},{name:"J75",actual_phase:75,cut:7}]));
 add("eight_coordinates2",eq(A.witnesses.eight_conditional_coordinates,["p70","p71"]));
 add("eight_cuts3",eq(A.witnesses.eight_conditional_cuts,[{name:"K69",actual_phase:69,cut:7},{name:"K70",actual_phase:70,cut:7},{name:"K71",actual_phase:71,cut:7}]));
 const decls=new Map(A.own_declarations.filter(d=>d.module===A.subjects[1].module).map(d=>[d.name,d]));
 const caller=A.caller.unchanged_assumptions.replace(/ :\s*$/,"");
 for(const name of ["caps_phase57_five_seventeen_four69two_seventh72_refined_profile","caps_phase57_five_seventeen_four69two_seventh72_eighteen_excluded","caps_phase57_five_seventeen_four69two_seventh69_eight_restricted"]){
  const d=decls.get(name);add(name+"_caller",!!d&&d.full_type.includes(caller));
  add(name+"_same105_obtain",!!d&&d.full_declaration.includes("⟨"+names.join(",")+","));
  add(name+"_no_public_width",!!d&&!/\(hw\d*\s*:/.test(d.full_type));
 }
 add("caller_parent_identical",P.caller.unchanged_assumptions.replace(/ :\s*$/,"")===caller);
 add("public_profile_metadata",A.caller.public_profile_type===decls.get("caps_phase57_five_seventeen_four69two_seventh72_refined_profile").full_type);
 add("internal_width8",current.includes("have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight"));
 const portFragments=[
 ["old72cut","C72.val=H rows base 72 7"],["old74cut","U74.val=H rows base 74 6"],
 ["J72cut","J72.val=H rows base 72 8"],["J73cut","J73.val=H rows base 73 7"],
 ["J74cut","J74.val=H rows base 74 7"],["J75cut","J75.val=H rows base 75 7"],
 ["high73zero","H rows base 73 6=0"],["high75zero","H rows base 75 6=0"],
 ["link72","C72.val=(r72+J72.val)/10"],["link73","(t73+J73.val)/10=0"],
 ["link74","U74.val=(u74+J74.val)/10"],["link75","(v75+J75.val)/10=0"],
 ["image72","t73=seventh73 r72 J72.val"],["image73","u74=seventh74 t73 J73.val"],["image74","v75=seventh75 u74 J74.val"]
 ];
 for(const [name,value]of portFragments)add("column_field_"+name,current.includes("  "+name+" : "+value));
 for(const [phase,k,r]of [[72,8,7],[73,7,7],[74,7,7],[75,7,7]])add("late_forward_"+phase,current.includes("width rows hc base hb "+phase+" (by decide) (by decide) "+k+" (by decide) hw"+k+" "+r+" (by decide)"));
 for(const phase of [69,70,71])add("eight_late_forward_"+phase,current.includes("width rows hc base hb "+phase+" (by decide) (by decide) 7 (by decide) hw7 7 (by decide)"));
 add("source72_same_old_new_link",current.includes("rw [←old.new_cut,←J72cut] at link72"));
 add("source74_same_old_new_link",current.includes("rw [←old.prior.bcut,←J74cut] at link74"));
 add("source73_zero_from_actual",current.includes("old.prior.acut.symm.trans A730")&&current.includes("link73.symm.trans high73"));
 add("source75_zero_from_actual",current.includes("old.prior.ccut.symm.trans V750")&&current.includes("link75.symm.trans high75"));
 add("eighteen_uses_same_root97",current.includes("A73 U74 V75 A76 B77 C78 D79 D72 C72 root.prior.prior.columns eighteen"));
 add("eighteen_witnesses_kept",current.includes("exact ⟨old,columns,not18,eight_columns,high71,source_values⟩"));
 add("eight_same_p72_coordinate",current.includes("p72 root.prior.prior.columns.pvalue")&&current.includes("root.prior.prior.columns.predecessor_values not18 eight"));
 add("eight_target_same_K71",current.includes("col.K71cut.symm.trans col.target_zero"));
 add("physical72_projection",current.includes("have pvalue := profile.prior.prior.prior.prior.prior.columns.pvalue")&&current.includes("profile.seventh72_ne_eighteen (pvalue.trans eighteen)"));
 add("eight_requires_eight_only",decls.get("caps_phase57_five_seventeen_four69two_seventh69_eight_restricted").full_type.includes("(eight : (Q rows base 69).getD 6 0=8)"));
 add("addition_two_files",V.files.length===2);
 for(let i=0;i<V.files.length;i++){const f=V.files[i],s=A.subjects[i];add("addition_"+i+"_absent",f.before===null);add("addition_"+i+"_path",f.path===s.relative_source);add("addition_"+i+"_exact",f.after_text===s.full_source&&eq(f.after,s.source));add("addition_"+i+"_forward_scope",f.forward==="Create only this exact new file in a future authorized source tree.");add("addition_"+i+"_inverse_scope",f.inverse==="Delete this exact new file; no existing source is edited.");}
 add("baseline_registry",eq(A.baseline.registry,C.registry.identity)&&R.length===1022);
 add("baseline_ledger",eq(A.baseline.consumption,C.ledger.identity)&&L.count===683);
 add("baseline_consumed",eq(A.canonical_consumed_source_ids,L.consumed_source_ids));
 add("baseline_selection",eq(A.baseline.native59_frozen_selection,C.selection.identity));
 add("baseline_inventory",eq(A.baseline.native59_inventory,C.inventory.identity));
 add("native59_projection74",A.native59_subjects.length===74);
 for(const s of A.native59_subjects){const n=native.get(s.module);add(s.module+"_selected59_source",!!n&&eq(s.source,n.source));add(s.module+"_selected59_imports",!!n&&eq(s.imports,n.imports));add(s.module+"_selected59_status",!!n&&s.status===n.status&&s.index===n.index);}
 for(const p of A.canonical_registry_projection){const r=registry.get(p.module);add(p.module+"_accepted_source",!!r&&eq(p.source,r.source));add(p.module+"_accepted_imports",!!r&&eq(p.imports,r.imports));}
 const statusCounts={};
 for(const n of A.current_boundary.nodes){
  statusCounts[n.status]=(statusCounts[n.status]||0)+1;
  if(n.status==="ACCEPTED1022_RESTORE_ONLY"){const r=registry.get(n.module);add(n.module+"_accepted_node",!!r&&eq(r.source,n.source)&&eq(r.imports,n.imports));}
  else if(n.status==="NATIVE59_RUNNING_OUTCOME_UNKNOWN"){const s=native.get(n.module);add(n.module+"_pending_node",!!s&&eq(s.source,n.source)&&eq(s.imports,n.imports)&&s.index===n.native59_index);add(n.module+"_unconsumed_frozen683",!L.consumed_source_ids.includes(n.source.git_blob));}
  else if(n.status==="PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59")add(n.module+"_parent_node",parents.has(n.module)&&eq(parents.get(n.module).source,n.source)&&eq(parents.get(n.module).imports,n.imports));
  else if(n.status==="NEW_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59")add(n.module+"_own_node",own.has(n.module));
  else add(n.module+"_known_status",false,n.status);
  for(const m of n.imports)add(n.module+"_import_"+m,m.startsWith("P196.")?nodes.has(m):["Std","Lean"].includes(m));
 }
 add("status_counts",statusCounts.ACCEPTED1022_RESTORE_ONLY===521&&statusCounts.NATIVE59_RUNNING_OUTCOME_UNKNOWN===38&&statusCounts.PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===8&&statusCounts.NEW_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===2&&nodes.size===569);
 const expected=A.current_boundary.nodes.flatMap(n=>n.imports.filter(to=>to.startsWith("P196.")).map(to=>[n.module,to]));
 add("project_edges_exact",eq(expected.map(JSON.stringify).sort(),A.current_boundary.edges.map(JSON.stringify).sort())&&expected.length===1188);
 add("project_edges_unique",new Set(expected.map(JSON.stringify)).size===1188);
 add("no_reported_missing_cycles",A.current_boundary.missing.length===0&&A.current_boundary.cycles.length===0);
 const active=new Set(),done=new Set(),cycles=[];
 function visit(m){if(active.has(m)){cycles.push(m);return;}if(done.has(m))return;active.add(m);for(const d of nodes.get(m).imports)if(nodes.has(d))visit(d);active.delete(m);done.add(m);}
 for(const m of own)visit(m);
 add("complete_reachable",done.size===569&&cycles.length===0&&Array.isArray(A.current_boundary.reachable_from_own)&&eq([...done].sort(),A.current_boundary.reachable_from_own.slice().sort()));
 for(const s of P.whole_sources){add(s.module+"_parent_source_preserved",sources.get(s.module)?.full_source===s.full_source);add(s.module+"_parent_identity_preserved",eq(sources.get(s.module)?.source,s.source));}
 for(const n of P.current_boundary.nodes){const nn=nodes.get(n.module);add(n.module+"_old_cone_source",!!nn&&eq(nn.source,n.source));add(n.module+"_old_cone_imports",!!nn&&eq(nn.imports,n.imports));}
 add("four_nine_api_exact",eq(A.parents.four_nine_api,C.parent_api.identity));
 add("four_nine_peer_exact",A.parents.closed_four_nine_peer.index===C.parent_peer.identity.git_blob);
 add("no_execution",Object.values(A.execution).every(v=>v===false));
 return {schema:"P196_P72_EIGHTEEN_INDEPENDENT_STATIC_CHECKS_V1",qualification:"Only own static source, declaration, caller-token, import-graph, identity and inverse comparisons. No Lean/compiler/provider/classifier/model/controller execution.",checks,counts:{checks:checks.length,findings:checks.filter(x=>!x.ok).length},findings:checks.filter(x=>!x.ok),boundary_status_counts:statusCounts,inventory:{whole_sources:29,own_declarations:33,direct_contracts:37,retained_declarations:360,private_aliases:3,old_witnesses:105,eighteen_conditional_witnesses:8,eight_conditional_witnesses:5,audits:21,modules:569,project_edges:1188}};
}