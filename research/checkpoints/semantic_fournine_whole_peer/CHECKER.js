function reviewFourNine(C,H){
 const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x);
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=(name,raw,p)=>{add(name+"_git_format",/^[0-9a-f]{40}$/.test(p.git_blob));add(name+"_bytes",H.utf8ByteLength(raw)===p.bytes);add(name+"_sha256",H.sha256Text(raw)===p.sha256);};
 const A=C.api.parsed,I=C.index.parsed,V=C.addition.parsed,R=C.registry.parsed,L=C.ledger.parsed,N=C.selection.parsed,X=C.refactor.parsed;
 const sources=new Map(A.whole_sources.map(x=>[x.module,x])),nodes=new Map(A.current_boundary.nodes.map(x=>[x.module,x]));
 const registry=new Map(R.map(x=>[x.module,x])),native=new Map(N.subjects.map(x=>[x.module,x])),parents=new Map(C.parent_inventory.parsed.subjects.map(x=>[x.module,x]));
 const own=new Set(A.subjects.map(x=>x.module));
 const imports=raw=>raw.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const options=raw=>raw.split("\n").filter(x=>/^set_option\s/.test(x));
 const audits=raw=>raw.split("\n").filter(x=>/^#print axioms\s/.test(x));
 for(const [name,x]of Object.entries(C.artifacts)){pin("artifact_"+name,x.raw,x.identity);add("artifact_"+name+"_readback",x.readback===true);}
 add("api_in_index",I.entries.some(x=>x.path==="API.json"&&eq(x.pin,C.api.identity)));
 add("addition_embedded_exact",eq(A.whole_addition_body,V)&&eq(A.whole_addition_inverse,C.addition.identity));
 add("refactor_embedded_exact",eq(A.logical_refactor_body,X)&&eq(A.logical_refactor_inverse,C.refactor.identity));
 add("source_counts",A.subjects.length===2&&A.whole_sources.length===27&&A.own_declarations.length===37);
 add("contract_counts",A.selected_defining_contracts.length===42&&A.retained_defining_contracts.length===323&&A.direct_private_helper_bindings.length===4);
 add("counts_index",eq(A.counts,I.counts));
 for(const s of A.whole_sources){
   pin(s.module+"_whole",s.full_source,s.source);
   add(s.module+"_imports",eq(imports(s.full_source),s.imports));
   add(s.module+"_boundary_source",eq(nodes.get(s.module)?.source,s.source));
   add(s.module+"_boundary_imports",eq(nodes.get(s.module)?.imports,s.imports));
 }
 for(let i=0;i<A.subjects.length;i++){
   const s=A.subjects[i],raw=C.own[i];
   add(s.module+"_remote_identity",eq(s.source,raw.identity));
   add(s.module+"_remote_full_source",s.full_source===raw.raw);
   add(s.module+"_index_source",I.entries.some(e=>e.path===s.relative_source&&eq(e.pin,s.source)));
   add(s.module+"_ordered_audits",eq(s.audits,audits(s.full_source)));
   add(s.module+"_outside74",!native.has(s.module)&&!registry.has(s.module)&&!L.consumed_source_ids.includes(s.source.git_blob));
   add(s.module+"_no_shortcut",!/\b(sorry|admit|native_decide)\b/.test(s.full_source));
   const declNames=[...s.full_source.matchAll(/^(?:private\s+)?(?:def|abbrev|theorem|structure)\s+([A-Za-z_]\w*)/gm)].map(m=>m[1]);
   add(s.module+"_own_declaration_inventory",eq(A.own_declarations.filter(d=>d.module===s.module).map(d=>d.name),declNames));
   add(s.module+"_namespace",s.full_source.includes("namespace W20ScalarT240.Terminal69NineSeventhFourNineExcluded"));
   add(s.module+"_options",eq(options(s.full_source),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 10000"]));
 }
 add("ordered_audit_count25",A.subjects.reduce((n,s)=>n+audits(s.full_source).length,0)===25);
 const groups={own:A.own_declarations,selected:A.selected_defining_contracts,retained:A.retained_defining_contracts};
 for(const [group,ds]of Object.entries(groups))for(let j=0;j<ds.length;j++){
   const d=ds[j],s=sources.get(d.module),id=group+"_"+j+"_"+d.qualified_name;
   add(id+"_whole_source_present",!!s);
   add(id+"_source_identity",!!s&&eq(d.source,s.source));
   add(id+"_declaration_exact",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
   add(id+"_type_prefix",d.full_declaration.startsWith(d.full_type));
   add(id+"_body_bytes",H.utf8ByteLength(d.full_declaration)===d.declaration_identity.bytes);
   add(id+"_body_sha",H.sha256Text(d.full_declaration)===d.declaration_identity.sha256);
   add(id+"_visibility",d.visibility==="private"?/^private\s/.test(d.full_declaration):!/^private\s/.test(d.full_declaration));
   if(group==="own"){
     const cut=d.full_declaration.indexOf(":=");
     add(id+"_complete_type",d.kind==="structure"?d.full_type.trimEnd()===d.full_declaration.trimEnd():cut>=0&&d.full_type.trimEnd()===d.full_declaration.slice(0,cut).trimEnd());
   }
 }
 for(const b of A.direct_private_helper_bindings){
   const binding=sources.get(b.binding_module),target=sources.get(b.target_module),use=sources.get(b.use_module);
   add(b.alias+"_binding_source",!!binding&&eq(binding.source,b.binding_source));
   add(b.alias+"_binding_text",!!binding&&binding.full_source.includes(b.full_binding));
   add(b.alias+"_ultimate_source",!!target&&eq(target.source,b.target_source));
   add(b.alias+"_ultimate_declaration",!!target&&target.full_source.includes(b.target_declaration.full_declaration));
   add(b.alias+"_ultimate_private",b.target_declaration.visibility==="private");
   add(b.alias+"_private_module_literal",b.full_binding.includes("\x60"+b.target_module));
   add(b.alias+"_private_name_literal",b.full_binding.includes("\x60"+b.target_qualified_name));
   add(b.alias+"_local_alias",!!use&&use.full_source.includes("private abbrev "+b.local_alias+" := "+b.alias));
   add(b.alias+"_local_source",!!use&&eq(b.use_source,use.source));
   for(const [routeName,route]of [["use",b.import_route],["target",b.target_import_route]])for(let i=0;i+1<route.length;i++)
     add(b.alias+"_"+routeName+"_route_"+i,nodes.get(route[i])?.imports.includes(route[i+1]));
 }
 const names=A.witnesses.prior.map(x=>x.name),current=A.subjects[1].full_source;
 add("witness105_exact_order",names.length===105&&eq(A.witnesses.prior,A.witnesses.current));
 add("old_witness_names_unique",new Set(names).size===105);
 add("conditional_nine_witnesses",A.witnesses.conditional_new_coordinates.length===4&&A.witnesses.conditional_new_bits.length===5&&A.witnesses.conditional_count===9);
 add("full_refined_prior_retained",current.includes("prior : Terminal65EightSeventhRefined.OriginalProfile width rows base "+names.join(" ")));
 add("full_no_seven_prior_retained",current.includes("no_seven : Terminal69NineSeventhSevenExcluded.OriginalProfile width rows base "+names.join(" ")));
 add("no_seven_same105_call",current.includes(names.join(" ")+" root"));
 const ownDeclarations=new Map(A.own_declarations.filter(d=>d.module===A.subjects[1].module).map(d=>[d.name,d]));
 for(const n of ["caps_phase57_five_seventeen_four69two_seventh69_refined_profile","caps_phase57_five_seventeen_four69two_seventh69_four_nine_excluded","caps_phase57_five_seventeen_four69two_seventh70_nine_excluded"]){
   const d=ownDeclarations.get(n);
   add(n+"_unchanged_caller",d.full_type.includes(A.caller.unchanged_assumptions));
   add(n+"_same105_obtain",d.full_declaration.includes("⟨"+names.join(",")+","));
 }
 const originalParent=A.selected_defining_contracts.find(d=>d.module.endsWith(".Terminal65EightSeventhRefinedActual")&&d.name.startsWith("caps_phase57"));
 add("unchanged_parent_caller",originalParent.full_type.includes(A.caller.unchanged_assumptions));
 add("conditional_scope_q70nine",current.includes("downstream_columns : (Q rows base 70).getD 6 0=9 →"));
 const columns=[
 ["A73cut","A73.val=H rows base 73 6"],["C72cut","C72.val=H rows base 72 7"],["K70cut","K70.val=H rows base 70 7"],["K71cut","K71.val=H rows base 71 7"],
 ["J71cut","J71.val=H rows base 71 8"],["J72cut","J72.val=H rows base 72 8"],["J73cut","J73.val=H rows base 73 7"],
 ["high70six","H rows base 70 6=1"],["high71six","H rows base 71 6=0"],
 ["incoming_cuts","A73.val=C72.val"],["link71","(r71+J71.val)/10=0"],["link72","C72.val=(r72+J72.val)/10"],["link73","A73.val=(r73+J73.val)/10"],
 ["positive","1≤r72"],["trap_ports","C72.val=1 ∧ r72=9 ∧ J72.val=1 ∧ J73.val=1"]
 ];
 for(const [field,type]of columns)add("column_field_"+field,current.includes("  "+field+" : "+type));
 add("old_new_cut72_join",current.includes("rw [←old.new_cut,←J72cut] at link72"));
 add("old_new_cut73_join",current.includes("rw [←old.prior.acut,←J73cut] at link73"));
 add("incoming_nine_same_profile",current.includes("(by simpa only [p72nine] using old.image) old.selected"));
 add("actual72_crop8_to7",current.includes("(step 72 ((Q rows base 72).take 8) J72.val).take 7"));
 add("actual71_crop8_to8",current.includes("(step 71 ((Q rows base 71).take 8) J71.val).take 8"));
 add("actual73_cut7_independent",current.includes("(step 73 ((Q rows base 73).take 7) J73.val).take 7"));
 add("typed_length72",current.includes("have len72 : (Q rows base 72).length=width := ports72.1"));
 add("moving_trap_same_rows72",current.includes("MovingColumnTrap.moving_no_trap width (base+72)")&&current.includes("(Q rows base 71) (Q rows base 72) (Q rows base 73) edge71 edge72"));
 add("moving_trap_depth8",current.includes("8 (by decide) col.width_eight low72 high72"));
 add("moving_trap_target7",current.includes("have high73 : H rows base 73 7=1")&&current.includes("(by simpa only [H,next72] using high73) previous"));
 add("previous_digit_actual_high8",current.includes("change ((Q rows base 72).getD 7 0+H rows base 72 8)%10=0"));
 add("internal_width8_chain",current.includes("have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight"));
 add("source_four_actual_image",current.includes("(image69_four K69.val (Nat.le_of_lt_succ K69.isLt))"));
 add("source_four_intermediate_ten",current.includes("have p70ten : p70=10 := by omega")&&current.includes("(image70_ten K70.val (Nat.le_of_lt_succ K70.isLt))"));
 add("source_four_actual_cover",current.includes("root.prior.prior.columns.predecessor_values not70")&&current.includes("predecessor_small_excluded p72 K71.val"));
 add("source_nine_actual_first_gate",current.includes("first_gate p70 K69.val K70.val")&&current.includes("exact not70 first.2.1"));
 add("addition_two_new_files",V.files.length===2);
 for(let i=0;i<V.files.length;i++){const f=V.files[i],s=A.subjects[i];add("addition_"+i+"_before_absent",f.before===null);add("addition_"+i+"_path",f.path===s.relative_source);add("addition_"+i+"_whole_bytes",f.after_text===s.full_source&&eq(f.after,s.source));add("addition_"+i+"_safe_forward",f.forward_operation==="CREATE_ONLY_IF_ABSENT");add("addition_"+i+"_safe_reverse",f.reverse_operation==="REMOVE_ONLY_EXACT_NEW_BYTES");add("addition_"+i+"_no_preexisting_edits",f.preexisting_files_changed.length===0);}
 add("refactor_two_regions",X.regions.length===2);
 for(let i=0;i<X.regions.length;i++){const r=X.regions[i],old=C.historical[i],cur=C.own[i];pin("refactor_"+i+"_old",r.before_text,r.before_source);pin("refactor_"+i+"_new",r.after_text,r.after_source);add("refactor_"+i+"_old_remote_exact",r.before_text===old.raw&&eq(r.before_source,old.identity));add("refactor_"+i+"_new_remote_exact",r.after_text===cur.raw&&eq(r.after_source,cur.identity));add("refactor_"+i+"_operation_scope",r.forward==="EXACT_WHOLE_TEXT_REPLACEMENT_IN_LOGICAL_DRAFT"&&r.reverse==="RESTORE_EXACT_EMBEDDED_BEFORE_TEXT");}
 add("refactor_historical_addition",eq(X.historical_addition,C.historical_addition.identity));
 add("canonical_registry_pin",eq(A.baseline.registry,C.registry.identity)&&R.length===1022);
 add("canonical_ledger_pin",eq(A.baseline.consumption,C.ledger.identity)&&L.count===683);
 add("canonical_consumed_ids",eq(A.canonical_consumed_source_ids,L.consumed_source_ids));
 add("native59_selection_pin",eq(A.baseline.native59_frozen_selection,C.selection.identity));
 add("native59_inventory_pin",eq(A.baseline.native59_inventory,C.inventory.identity));
 add("native59_projection74",A.native59_subjects.length===74);
 for(const s of A.native59_subjects){const n=native.get(s.module);add(s.module+"_selected59_source",!!n&&eq(s.source,n.source));add(s.module+"_selected59_imports",!!n&&eq(s.imports,n.imports));add(s.module+"_selected59_status",!!n&&s.status===n.status&&s.index===n.index);}
 for(const p of A.canonical_registry_projection){const r=registry.get(p.module);add(p.module+"_accepted_source",!!r&&eq(p.source,r.source));add(p.module+"_accepted_imports",!!r&&eq(p.imports,r.imports));}
 const statusCounts={};
 for(const n of A.current_boundary.nodes){
  statusCounts[n.status]=(statusCounts[n.status]||0)+1;
  if(n.status==="ACCEPTED1022_RESTORE_ONLY"){const r=registry.get(n.module);add(n.module+"_accepted_node",!!r&&eq(r.source,n.source)&&eq(r.imports,n.imports));}
  else if(n.status==="NATIVE59_RUNNING_OUTCOME_UNKNOWN"){const s=native.get(n.module);add(n.module+"_pending_node",!!s&&eq(s.source,n.source)&&eq(s.imports,n.imports)&&s.index===n.native59_index);add(n.module+"_unconsumed_at_frozen683",!L.consumed_source_ids.includes(n.source.git_blob));}
  else if(n.status==="PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59")add(n.module+"_parent_node",parents.has(n.module)&&eq(parents.get(n.module).source,n.source)&&eq(parents.get(n.module).imports,n.imports));
  else if(n.status==="NEW_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59")add(n.module+"_own_node",own.has(n.module));
  else add(n.module+"_known_status",false,n.status);
  for(const m of n.imports)add(n.module+"_import_"+m,m.startsWith("P196.")?nodes.has(m):["Std","Lean"].includes(m));
 }
 add("boundary_counts_exact",statusCounts.ACCEPTED1022_RESTORE_ONLY===521&&statusCounts.NATIVE59_RUNNING_OUTCOME_UNKNOWN===38&&statusCounts.PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===6&&statusCounts.NEW_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===2&&nodes.size===567);
 const expectedEdges=A.current_boundary.nodes.flatMap(n=>n.imports.filter(to=>to.startsWith("P196.")).map(to=>[n.module,to]));
 add("project_edge_inventory_exact",eq(expectedEdges.map(JSON.stringify).sort(),A.current_boundary.edges.map(JSON.stringify).sort())&&expectedEdges.length===1185);
 add("no_reported_missing_or_cycles",A.current_boundary.missing.length===0&&A.current_boundary.cycles.length===0);
 const active=new Set(),done=new Set(),cycles=[];
 function visit(m){if(active.has(m)){cycles.push(m);return;}if(done.has(m))return;active.add(m);for(const d of nodes.get(m).imports)if(nodes.has(d))visit(d);active.delete(m);done.add(m);}
 for(const m of own)visit(m);
 add("complete_reachable_cone",done.size===567&&cycles.length===0&&A.current_boundary.reachable_from_own===567);
 for(const p of C.parent_inventory.parsed.subjects){add(p.module+"_whole_parent_bytes",sources.get(p.module)?.full_source===p.full_source||eq(sources.get(p.module)?.source,p.source));}
 add("parent_refinement_peer_exact",A.parents.find(p=>p.name==="seventh67_ten_refinement").independent_peer===C.refinement_peer.identity.git_blob);
 add("parent_no_seven_peer_exact",A.parents.find(p=>p.name==="seventh69_not_seven").independent_peer===C.noseven_peer.identity.git_blob);
 add("no_execution_claim",Object.values(A.execution).every(v=>v===false));
 return {schema:"P196_FOUR_NINE_INDEPENDENT_SOURCE_CHECKS_V1",qualification:"Static exact source, declaration, witness, import-cone and inverse comparisons only. No Lean, provider, classifier, scalar model, certificate or controller execution.",checks,counts:{checks:checks.length,findings:checks.filter(x=>!x.ok).length},findings:checks.filter(x=>!x.ok),boundary_status_counts:statusCounts,inventory:{whole_sources:27,own_declarations:37,selected_contracts:42,retained_contracts:323,private_aliases:4,old_witnesses:105,conditional_new_witnesses:9,audits:25}};
}
