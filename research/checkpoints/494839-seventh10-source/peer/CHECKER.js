function reviewRefinement(C,H){
 const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x);
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const A=C.api.parsed,I=C.index.parsed,V=C.inverse.parsed,R=C.registry.parsed,L=C.ledger.parsed,N=C.inventory.parsed;
 const sources=new Map(A.whole_sources.map(x=>[x.module,x])),nodes=new Map(A.current_boundary.nodes.map(x=>[x.module,x]));
 const registry=new Map(R.map(x=>[x.module,x])),native=new Map(N.subjects.map(x=>[x.module,x]));
 const own=new Set(A.subjects.map(x=>x.module)),parents=new Map(C.parentPeer.parsed.subjects.map(x=>[x.module,x]));
 const imports=raw=>raw.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const options=raw=>raw.split("\n").filter(x=>/^set_option\s/.test(x));
 const audits=raw=>raw.split("\n").filter(x=>/^#print axioms\s/.test(x));
 for(const [name,x]of Object.entries(C.artifacts)){add("artifact_"+name+"_bytes",H.utf8ByteLength(x.raw)===x.identity.bytes);add("artifact_"+name+"_sha256",H.sha256Text(x.raw)===x.identity.sha256);}
 add("api_in_index",I.files.some(x=>x.path==="API.json"&&eq({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256},C.api.identity)));
 add("inverse_embedded_exact",A.whole_addition_inverse.raw===C.inverse.raw&&eq(A.whole_addition_inverse.pin,C.inverse.identity));
 add("source_counts",A.subjects.length===2&&A.whole_sources.length===20&&A.own_declarations.length===33);
 add("contract_counts",A.selected_defining_contracts.length===48&&A.retained_defining_contracts.length===247&&A.direct_private_helper_bindings.length===3);
 for(const s of A.whole_sources){
   add(s.module+"_bytes",H.utf8ByteLength(s.full_source)===s.source.bytes);
   add(s.module+"_sha",H.sha256Text(s.full_source)===s.source.sha256);
   add(s.module+"_imports",eq(imports(s.full_source),s.imports));
   add(s.module+"_boundary_source",eq(nodes.get(s.module)?.source,s.source));
   if(s.options)add(s.module+"_options",eq(options(s.full_source),s.options));
   if(s.literal_ordered_audits)add(s.module+"_audits",eq(audits(s.full_source),s.literal_ordered_audits));
 }
 for(let i=0;i<A.subjects.length;i++){
   const s=A.subjects[i],raw=C.own[i];
   add(s.module+"_remote_identity",eq(s.source,raw.identity));
   add(s.module+"_remote_full_source",s.full_source===raw.raw);
   add(s.module+"_index_source",eq(I.sources[i].source,s.source));
   add(s.module+"_index_audits",eq(I.sources[i].audits,audits(s.full_source)));
   add(s.module+"_outside74",!native.has(s.module)&&!registry.has(s.module)&&!L.consumed_source_ids.includes(s.source.git_blob));
   add(s.module+"_no_unproved_shortcut",!/\b(sorry|admit|native_decide)\b/.test(s.full_source));
 }
 add("ordered_audit_count21",A.subjects.reduce((n,s)=>n+audits(s.full_source).length,0)===21);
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
   for(const [routeName,route]of [["use",b.import_route],["target",b.target_import_route]])for(let i=0;i+1<route.length;i++)
     add(b.alias+"_"+routeName+"_route_"+i,nodes.get(route[i])?.imports.includes(route[i+1]));
 }
 add("caller_assumptions_exact",A.caller.original_assumptions===A.caller.current_assumptions&&A.caller.unchanged===true);
 add("caller_old_type_embedded",A.caller.original_full_declaration.full_type.includes(A.caller.original_assumptions));
 add("caller_new_type_embedded",A.caller.current_full_declaration.full_type.includes(A.caller.current_assumptions));
 add("witness105_exact_order",A.witnesses.prior.length===105&&eq(A.witnesses.prior,A.witnesses.current));
 add("conditional_ten_witnesses",A.witnesses.conditional_new.length===10&&A.witnesses.conditional_total===115&&A.witnesses.conditional_hypothesis==="p67 ≠ 10");
 const names=A.witnesses.prior.map(x=>x.name),extra=A.witnesses.conditional_new.map(x=>x.name);
 add("old_witness_names_unique",new Set(names).size===105);
 add("fresh_names_disjoint",extra.every(x=>!names.includes(x))&&new Set(extra).size===10);
 const current=A.subjects[1].full_source;
 add("full_prior_retained",current.includes("prior : Terminal65EightSeventhIncoming.OriginalProfile width rows base "+names.join(" ")));
 add("old_witness_profile_application",current.includes("OriginalProfile width rows base "+names.join(" ")));
 add("conditional_column_scope",current.includes("columns : p67≠10 →"));
 add("final_original_caller_no_extra_premise",A.endpoint.full_type.includes(A.caller.current_assumptions));
 const columns=[
 ["old66cut","K66.val=H rows base 66 7"],["old67cut","K67.val=H rows base 67 7"],["old68cut","K68.val=H rows base 68 7"],
 ["J66cut","J66.val=H rows base 66 8"],["J67cut","J67.val=H rows base 67 8"],["J68cut","J68.val=H rows base 68 8"],
 ["J69cut","J69.val=H rows base 69 7"],["J70cut","J70.val=H rows base 70 7"],
 ["high67seven","H rows base 67 7=1"],["high68seven","H rows base 68 7=1"],["high70six","H rows base 70 6=1"],
 ["link66","K66.val=(r66+J66.val)/10"],["link67","(r67+J67.val)/10=1"],["link68","(r68+J68.val)/10=1"],["link70","(r70+J70.val)/10=1"],
 ["low68seven","lowCarryAt (Q rows base 68) (leftLow (base+68) (cut (base+68))) 7=1"],
 ["low69six","lowCarryAt (Q rows base 69) (leftLow (base+69) (cut (base+69))) 6=1"]
 ];
 for(const [field,type]of columns)add("column_field_"+field,current.includes("  "+field+" : "+type));
 add("image66_old_new_carry_join",current.includes("rw [←old66cut,←J66cut] at link66")&&current.includes("rw [←link66] at image"));
 add("image68_crop_depth",current.includes("(Q rows base 69).take 7=(step 68 ((Q rows base 68).take 8) J68.val).take 7"));
 add("target70_actual_cut_recurrence",current.includes("change H rows base 70 6=(r70+H rows base 70 7)/10 at link70")&&current.includes("rw [high70,←J70cut] at link70"));
 add("internal_width8_chain",current.includes("have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight"));
 add("source_delay_bound_keeps_K66",current.includes("old.columns.selected not_ten")&&current.includes("incoming_upper p66 r66 K66.val r67 delay image67"));
 add("pure_target_port_reused",current.includes("target_ten_ports p67 K67.val p68 K68.val s69 old.prior.columns.selected ten"));
 add("remaining_source_port_reused",current.includes("remaining_ports p65 K65.val p66 K66.val p67 old.columns.selected ten"));
 add("inverse_two_new_files",V.changes.length===2&&V.existing_source_mutations.length===0);
 for(const ch of V.changes){const s=sources.get(ch.module);add(ch.module+"_addition_before_absent",ch.before===null);add(ch.module+"_addition_exact",!!s&&eq(ch.after,s.source)&&ch.after_full_source===s.full_source);add(ch.module+"_safe_inverse",ch.forward==="ADD_EXACT_FILE"&&ch.reverse==="DELETE_ONLY_IF_EXACT_SOURCE_IDENTITY_MATCHES");}
 for(const p of V.unchanged_parents){add(p.module+"_parent_peer_exact",eq(parents.get(p.module)?.source,p.source)&&eq(sources.get(p.module)?.source,p.source));}
 add("parent_peer_closed",C.parentPeer.parsed.status==="CLOSED_SOURCE_REVIEW_NO_AMENDMENT"&&C.parentPeer.parsed.counts.findings===0);
 add("canonical_baseline_registry",eq(A.baseline.registry,C.registry.identity)&&R.length===1022);
 add("canonical_baseline_consumption",eq(A.baseline.consumption,C.ledger.identity)&&L.count===683);
 add("canonical_consumed_ids_exact",eq(A.canonical_consumed_source_ids,L.consumed_source_ids));
 add("native59_inventory_pin",eq(A.baseline.native59_inventory,C.inventory.identity));
 add("native59_subject_projection74",A.native59_subjects.length===74);
 for(const s of A.native59_subjects){const n=native.get(s.module);add(s.module+"_selected59_source",!!n&&eq(s.source,n.source));add(s.module+"_selected59_imports",!!n&&eq(s.imports,n.imports));add(s.module+"_selected59_status",!!n&&s.status===n.status&&s.index===n.index);}
 for(const p of A.canonical_registry_projection){const r=registry.get(p.module);add(p.module+"_accepted_source",!!r&&eq(p.source,r.source));add(p.module+"_accepted_imports",!!r&&eq(p.imports,r.imports));}
 const statusCounts={};
 for(const n of A.current_boundary.nodes){
  statusCounts[n.status]=(statusCounts[n.status]||0)+1;
  if(n.status==="ACCEPTED1022_RESTORE_ONLY"){const r=registry.get(n.module);add(n.module+"_accepted_node",!!r&&eq(r.source,n.source)&&eq(r.imports,n.imports));}
  else if(n.status==="NATIVE59_PREPARED_SOURCE_NO_OUTCOME_CLAIM"){const s=native.get(n.module);add(n.module+"_pending_node",!!s&&eq(s.source,n.source)&&eq(s.imports,n.imports)&&s.index===n.native59_index);add(n.module+"_pending_not_consumed",!L.consumed_source_ids.includes(n.source.git_blob));}
  else if(n.status==="PARENT_SOURCE_ONLY_OUTSIDE_NATIVE59")add(n.module+"_parent_node",parents.has(n.module)&&eq(parents.get(n.module).source,n.source));
  else if(n.status==="NEW_SOURCE_ONLY_OUTSIDE_NATIVE59")add(n.module+"_own_node",own.has(n.module));
  else add(n.module+"_known_status",false,n.status);
  for(const m of n.imports)add(n.module+"_import_"+m,m.startsWith("P196.")?nodes.has(m):["Std","Lean"].includes(m));
 }
 add("boundary_counts_exact",statusCounts.ACCEPTED1022_RESTORE_ONLY===521&&statusCounts.NATIVE59_PREPARED_SOURCE_NO_OUTCOME_CLAIM===38&&statusCounts.PARENT_SOURCE_ONLY_OUTSIDE_NATIVE59===2&&statusCounts.NEW_SOURCE_ONLY_OUTSIDE_NATIVE59===2&&nodes.size===563);
 const expectedEdges=A.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to})));
 const edgeKey=e=>e.from+" -> "+e.to;
 add("edge_inventory_exact",eq(expectedEdges.map(edgeKey).sort(),A.current_boundary.edges.map(edgeKey).sort())&&expectedEdges.length===1208);
 add("no_reported_missing_or_cycles",A.current_boundary.missing.length===0&&A.current_boundary.cycles.length===0);
 const active=new Set(),done=new Set(),cycles=[];
 function visit(m){if(active.has(m)){cycles.push(m);return;}if(done.has(m))return;active.add(m);for(const d of nodes.get(m).imports)if(nodes.has(d))visit(d);active.delete(m);done.add(m);}
 for(const m of own)visit(m);
 add("complete_reachable_cone",done.size===563&&cycles.length===0);
 add("no_execution_claim",Object.values(A.execution).every(v=>v===0));
 return {schema:"P196_FRONTIER65_TO70_INDEPENDENT_SOURCE_CHECKS_V1",qualification:"Static text, source identity, declaration, witness, import-graph and inverse comparisons only. No theorem, classifier, model, source, Lean or controller execution.",checks,counts:{checks:checks.length,findings:checks.filter(x=>!x.ok).length},findings:checks.filter(x=>!x.ok),boundary_status_counts:statusCounts,inventory:{whole_sources:20,own_declarations:33,selected_contracts:48,retained_contracts:247,private_aliases:3,old_witnesses:105,conditional_new_witnesses:10,audits:21}};
}