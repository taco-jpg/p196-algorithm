function reviewP72Nine(C,H){
 const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x);
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=(name,raw,p)=>{add(name+"_git_format",/^[0-9a-f]{40}$/.test(p.git_blob));add(name+"_bytes",H.utf8ByteLength(raw)===p.bytes);add(name+"_sha256",H.sha256Text(raw)===p.sha256)};
 const A=C.api.parsed,I=C.index.parsed,V=C.addition.parsed,R=C.registry.parsed,L=C.ledger.parsed,N=C.selection.parsed,P=C.parent_api.parsed;
 const sources=new Map(A.whole_sources.map(x=>[x.module,x])),nodes=new Map(A.current_boundary.nodes.map(x=>[x.module,x]));
 const registry=new Map(R.map(x=>[x.module,x])),native=new Map(N.subjects.map(x=>[x.module,x])),parents=new Map(C.parent_inventory.parsed.subjects.map(x=>[x.module,x]));
 const own=new Set(A.subjects.map(x=>x.module)),imports=raw=>raw.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/)),options=raw=>raw.split("\n").filter(x=>/^set_option\s/.test(x)),audits=raw=>raw.split("\n").filter(x=>/^#print axioms\s/.test(x));
 for(const[name,x]of Object.entries(C.artifacts)){pin("artifact_"+name,x.raw,x.identity);add("artifact_"+name+"_readback",x.readback===true)}
 add("api_index_exact",eq(I.complete_api,C.api.identity));
 add("addition_index_exact",eq(I.whole_addition_inverse,C.addition.identity));
 add("addition_embedded_exact",eq(A.whole_addition_body,V)&&eq(A.whole_addition_inverse,C.addition.identity));
 add("source_counts",A.subjects.length===2&&A.whole_sources.length===29&&A.own_declarations.length===30);
 add("contract_counts",A.selected_defining_contracts.length===49&&A.retained_defining_contracts.length===360&&A.direct_private_helper_bindings.length===4);
 for(const s of A.whole_sources){
  pin(s.module+"_whole",s.full_source,s.source);add(s.module+"_imports",eq(imports(s.full_source),s.imports));
  add(s.module+"_boundary_source",eq(nodes.get(s.module)?.source,s.source));add(s.module+"_boundary_imports",eq(nodes.get(s.module)?.imports,s.imports));
 }
 for(let i=0;i<A.subjects.length;i++){
  const s=A.subjects[i],remote=C.own[i],ix=I.subjects[i];
  add(s.module+"_remote_identity",eq(s.source,remote.identity));add(s.module+"_remote_source",s.full_source===remote.raw);
  add(s.module+"_index",eq(ix,{...s,full_source:undefined}));
  add(s.module+"_audit_lines",eq(s.audit_lines,audits(s.full_source)));
  add(s.module+"_audit_names",eq(s.audits,s.audit_lines.map(x=>"W20ScalarT240.Terminal72NineSeventhExcluded."+x.slice("#print axioms ".length))));
  add(s.module+"_outside74",!native.has(s.module)&&!registry.has(s.module)&&!A.known_consumption_source_ids.includes(s.source.git_blob));
  add(s.module+"_no_shortcut",!/\b(sorry|admit|native_decide)\b/.test(s.full_source));
  const names=[...s.full_source.matchAll(/^(?:private\s+)?(?:def|abbrev|theorem|structure)\s+([A-Za-z_]\w*)/gm)].map(m=>m[1]);
  add(s.module+"_all_own_declarations",eq(A.own_declarations.filter(d=>d.module===s.module).map(d=>d.name),names));
  add(s.module+"_namespace",s.full_source.includes("namespace W20ScalarT240.Terminal72NineSeventhExcluded"));
  add(s.module+"_options",eq(options(s.full_source),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 10000"]));
 }
 add("audit_count18",A.subjects.reduce((n,s)=>n+s.audits.length,0)===18);
 for(const[group,ds]of Object.entries({own:A.own_declarations,selected:A.selected_defining_contracts,retained:A.retained_defining_contracts}))for(let j=0;j<ds.length;j++){
  const d=ds[j],s=sources.get(d.module),key=group+"_"+j+"_"+d.qualified_name;
  add(key+"_whole_present",!!s);add(key+"_source_identity",!!s&&eq(d.source,s.source));
  add(key+"_full_body",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  add(key+"_type_prefix",d.full_declaration.startsWith(d.full_type));
  add(key+"_bytes",H.utf8ByteLength(d.full_declaration)===d.declaration_identity.bytes);
  add(key+"_sha256",H.sha256Text(d.full_declaration)===d.declaration_identity.sha256);
  add(key+"_visibility",d.visibility==="private"?/^private\s/.test(d.full_declaration):!/^private\s/.test(d.full_declaration));
  if(group==="own"){const cut=d.full_declaration.indexOf(":=");add(key+"_full_type",d.kind==="structure"?d.full_type.trimEnd()===d.full_declaration.slice(0,d.full_declaration.indexOf(" where")).trimEnd():cut>=0&&d.full_type.trimEnd()===d.full_declaration.slice(0,cut).trimEnd())}
 }
 for(const b of A.direct_private_helper_bindings){
  const binding=sources.get(b.binding_module),target=sources.get(b.target_module),use=sources.get(b.use_module);
  add(b.alias+"_binding_source",binding&&eq(binding.source,b.binding_source));add(b.alias+"_binding_text",binding?.full_source.includes(b.full_binding));
  add(b.alias+"_target_source",target&&eq(target.source,b.target_source));add(b.alias+"_target_body",target?.full_source.includes(b.target_declaration.full_declaration));
  add(b.alias+"_private",b.target_declaration.visibility==="private");
  add(b.alias+"_mkPrivateName",b.full_binding.includes("\x60"+b.target_module)&&b.full_binding.includes("\x60"+b.target_qualified_name));
  add(b.alias+"_local",use?.full_source.includes("private abbrev "+b.local_alias+" := "+b.alias));add(b.alias+"_use_source",use&&eq(use.source,b.use_source));
  for(const route of [b.import_route,b.target_import_route])for(let j=0;j+1<route.length;j++)add(b.alias+"_route_"+route[j],nodes.get(route[j])?.imports.includes(route[j+1]));
 }
 const names=A.witnesses.prior.map(x=>x.name),current=A.subjects[1].full_source,decls=new Map(A.own_declarations.filter(x=>x.module===A.subjects[1].module).map(x=>[x.name,x]));
 add("prior_witness105",names.length===105&&new Set(names).size===105&&A.witnesses.prior_count===105&&A.witnesses.current_unconditional_count===105&&eq(A.witnesses.prior,P.witnesses.prior));
 add("entire_prior_retained",current.includes("prior : Terminal69NineSeventhFourNineExcluded.OriginalProfile width rows base "+names.join(" ")));
 add("prior_value_kept",current.includes("prior := old"));
 add("nine_coordinates",eq(A.witnesses.conditional_nine_coordinates,["r72","r73","r74","r75"]));
 add("nine_fresh_cuts",eq(A.witnesses.conditional_nine_bits,[{name:"J72",phase:72,cut:8},{name:"J73",phase:73,cut:7},{name:"J74",phase:74,cut:7},{name:"J75",phase:75,cut:7}]));
 add("six_coordinates",eq(A.witnesses.conditional_six_coordinates,["p70","p71"]));
 add("six_fresh_cuts",eq(A.witnesses.conditional_six_bits,[{name:"K69",phase:69,cut:7},{name:"K70",phase:70,cut:7},{name:"K71",phase:71,cut:7}]));
 const caller=A.caller.unchanged_assumptions.replace(/ :\s*$/,"");
 for(const name of ["caps_phase57_five_seventeen_four69two_seventh72_refined_profile","caps_phase57_five_seventeen_four69two_late_nine_fourteen_excluded","caps_phase57_five_seventeen_four69two_late_refined_values","caps_phase57_five_seventeen_four69two_seventh69_six_port"]){
  const d=decls.get(name);add(name+"_caller",d?.full_type.includes(caller));add(name+"_no_extra_width",d&&!/\(hw\d*\s*:/.test(d.full_type));add(name+"_same_witness_order",d?.full_declaration.includes("⟨"+names.join(",")+","));
 }
 add("caller_parent_same",P.caller.unchanged_assumptions.replace(/ :\s*$/,"")===caller);
 add("original_internal_width8",current.includes("have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight"));
 add("same_root105",current.includes("have root := old.prior.prior"));
 add("same_root97",current.includes("have incoming := root.prior.prior.columns"));
 add("same_root101_columns",current.includes("have col := root.prior.columns.prior"));
 add("same_nextone_path",current.includes("have oldNext := root.prior.prior.prior.prior.prior.prior"));
 for(const b of A.actual_forward_bindings){add("forward_exact_"+b.bit,current.includes(b.exact_call));add("cut_exact_"+b.bit,current.includes(b.exact_join));add("forward_phase_cut_"+b.bit,b.cut===b.source_crop&&b.target_crop===(b.actual_phase===72?7:b.source_crop))}
 for(const c of A.actual_old_new_cut_links){add("link_field_"+c.field,current.includes(c.field+" : "+c.old_bit+".val=("+(c.phase===72?"r72":c.phase===73?"r73":c.phase===74?"r74":"r75")+"+"+c.new_bit+".val)/10"));add("link_depth_"+c.field,c.new_cut===c.old_cut+1)}
 const fragments=[
 ["source72_link","rw [←old.new_cut,←J72cut] at link72"],
 ["source73_link","rw [←old.prior.acut,←J73cut] at link73"],
 ["source74_link","rw [←old.prior.bcut,←J74cut] at link74"],
 ["source75_link","rw [←old.prior.ccut,←J75cut] at link75"],
 ["zero73_same","have zero73 : A73.val=0 := col.incoming_cuts.trans zero"],
 ["zero75_same","have zero75 : V75.val=0 := (col.zero_port zero).2.2.2"],
 ["zero_all_gates","col.image73 (col.image74_zero zero) (col.link75.symm.trans zero75)"],
 ["one_target_link","col.incoming_cuts.symm.trans col.link73"],
 ["one_trap_bounds","r72 r73 J72.val J73.val C72.val col.bounds.1 J72bound"],
 ["one_literal72","(Q rows base 72).take 8=[7,13,8,16,15,4,9,9]"],
 ["one_low72","Terminal69NineSeventhFourNineExcluded.low72_eight _ (leftLow_le_one _ _)"],
 ["one_previous","((Q rows base 72).getD 7 0+H rows base 72 8)%10=0"],
 ["one_actual_edges","(Q rows base 71) (Q rows base 72) (Q rows base 73) edge71 edge72"],
 ["one_cut8_trap","8 (by decide) col.width_eight low72 high72"],
 ["one_target_cut7","(by simpa only [H,next72] using high73) previous"],
 ["six_same_p72","exact old.pvalue.trans ((image_value _ _ 7 6 (by decide) out).trans"],
 ["six_cover","image71next old.predecessor_values not_nine"],
 ["six_same_root97_image","(by simpa only [predecessor.2.2] using old.image) old.selected"],
 ["n14_exact_preimage","source_fourteen_excluded p72 C72.val n73 incoming.predecessor not_nine"],
 ["physical72_endpoint","profile.seventh72_ne_nine (profile.p72value.trans nine)"],
 ["physical73_endpoint","profile.sixth73_ne_fourteen (profile.n73value.trans fourteen)"],
 ["free_K70","K70cut := K70cut"]
 ];
 for(const[n,t]of fragments)add("port_"+n,current.includes(t));
 add("six_port_no_K70_constraint",!decls.get("caps_phase57_five_seventeen_four69two_seventh69_six_port").full_type.includes("H rows base 70 7"));
 add("six_port_conditional_only",decls.get("caps_phase57_five_seventeen_four69two_seventh69_six_port").full_type.includes("(Q rows base 69).getD 6 0=6 →"));
 add("addition_two",V.operation==="ADD_TWO_NEW_MODULES_ONLY"&&V.additions.length===2&&V.parent_source_mutations===0);
 add("addition_before_exact",eq(V.before,P.whole_sources.map(x=>({module:x.module,source:x.source}))));
 add("addition_after_exact",eq(V.after,A.whole_sources.map(x=>({module:x.module,source:x.source}))));
 add("addition_forward",eq(V.after,[...V.additions.map(x=>({module:x.module,source:x.source})),...V.before]));
 add("addition_inverse",eq(V.after.filter(x=>!own.has(x.module)),V.before));
 for(let j=0;j<2;j++)add("addition_body_"+j,eq(V.additions[j],A.subjects[j]));
 add("baseline_registry",eq(A.baseline.project_registry,C.registry.identity)&&R.length===1022);
 add("baseline_ledger",eq(A.baseline.native59_frozen_consumption,C.ledger.identity)&&L.count===683);
 add("baseline_selection",eq(A.baseline.native59_selection,C.selection.identity));
 add("stock_overlay_identity",eq(A.baseline.known_stock_overlay,C.stock.identity));
 add("stock_overlay_ids",eq(A.known_consumption_source_ids,C.stock.parsed.consumed_source_ids)&&A.known_consumption_source_ids.length===685&&L.consumed_source_ids.every(x=>A.known_consumption_source_ids.includes(x)));
 add("historical_unknown_qualified",A.baseline.native59_source_outcomes==="UNKNOWN");
 for(const s of A.native59_subjects){const n=native.get(s.module);add(s.module+"_frozen59_source",n&&eq(s.source,n.source));add(s.module+"_frozen59_imports",n&&eq(s.imports,n.imports));add(s.module+"_frozen59_index",n&&n.index===s.index)}
 for(const r of A.canonical_registry_projection){const x=registry.get(r.module);add(r.module+"_canonical_source",x&&eq(x.source,r.source));add(r.module+"_canonical_imports",x&&eq(x.imports,r.imports))}
 const statusCounts={};
 for(const n of A.current_boundary.nodes){
  statusCounts[n.status]=(statusCounts[n.status]||0)+1;
  if(n.status==="ACCEPTED1022_RESTORE_ONLY"){const r=registry.get(n.module);add(n.module+"_accepted_node",r&&eq(r.source,n.source)&&eq(r.imports,n.imports))}
  else if(n.status==="NATIVE59_TERMINAL_SOURCE_OUTCOMES_UNKNOWN"){const s=native.get(n.module);add(n.module+"_selected_node",s&&eq(s.source,n.source)&&eq(s.imports,n.imports)&&s.index===n.native59_index);const row=C.reconciled.rows.find(x=>x.module===n.module);add(n.module+"_original59_disposition",row&&eq(row.source,n.source))}
  else if(n.status==="PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59"){const p=parents.get(n.module);add(n.module+"_parent_node",p&&eq(p.source,n.source)&&eq(p.imports,n.imports))}
  else if(n.status==="SOURCE_ONLY_UNCOMPILED_UNINVOKED_OUTSIDE_NATIVE59")add(n.module+"_own_node",own.has(n.module));
  else add(n.module+"_known_status",false,n.status);
  for(const m of n.imports)add(n.module+"_import_"+m,m.startsWith("P196.")?nodes.has(m):["Std","Lean"].includes(m));
 }
 add("boundary_counts",nodes.size===569&&statusCounts.ACCEPTED1022_RESTORE_ONLY===521&&statusCounts.NATIVE59_TERMINAL_SOURCE_OUTCOMES_UNKNOWN===38&&statusCounts.PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===8&&statusCounts.SOURCE_ONLY_UNCOMPILED_UNINVOKED_OUTSIDE_NATIVE59===2);
 const expected=A.current_boundary.nodes.flatMap(n=>n.imports.filter(x=>x.startsWith("P196.")).map(to=>[n.module,to]));
 add("project_edges_exact",expected.length===1188&&eq(expected.map(JSON.stringify).sort(),A.current_boundary.edges.map(JSON.stringify).sort()));
 add("project_edges_unique",new Set(expected.map(JSON.stringify)).size===1188);
 add("no_reported_cycles_missing",A.current_boundary.cycles.length===0&&A.current_boundary.missing.length===0);
 const active=new Set(),done=new Set(),cycles=[];
 function visit(m){if(active.has(m)){cycles.push(m);return}if(done.has(m))return;active.add(m);for(const x of nodes.get(m).imports)if(nodes.has(x))visit(x);active.delete(m);done.add(m)}
 for(const m of own)visit(m);add("complete_reachable",cycles.length===0&&done.size===569&&A.current_boundary.reachable_from_own===569);
 for(const s of P.whole_sources){add(s.module+"_parent_text_exact",sources.get(s.module)?.full_source===s.full_source);add(s.module+"_parent_source_exact",eq(sources.get(s.module)?.source,s.source))}
 for(const n of P.current_boundary.nodes){const nn=nodes.get(n.module);add(n.module+"_parent_cone_source",nn&&eq(nn.source,n.source));add(n.module+"_parent_cone_imports",nn&&eq(nn.imports,n.imports))}
 add("parent_api_pin",eq(A.parents[0].api,C.parent_api.identity));
 add("no_execution",Object.values(A.execution).every(v=>v===0));
 const findings=checks.filter(x=>!x.ok);
 return{schema:"P196_P72_NINE_INDEPENDENT_STATIC_CHECKS_V1",qualification:"Own static text, exact-source, declaration, import, caller, actual-cut and inverse checks only; no Lean, classifier, model, provider, controller or helper execution.",checks,counts:{checks:checks.length,findings:findings.length},findings,boundary_status_counts:statusCounts,inventory:{whole_sources:29,own_declarations:30,direct_contracts:49,retained_declarations:360,private_aliases:4,old_witnesses:105,conditional_nine_witnesses:8,conditional_six_witnesses:5,audits:18,modules:569,project_edges:1188}};
}
