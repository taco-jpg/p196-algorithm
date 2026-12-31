function verifySixEightLateReturn(api, selection, inverse, parentApi, rootHandoff, sdkSource, P) {
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(ok?{}:{detail})});
  const identity=(raw,pin,label)=>{
    const h=P.textPin(raw);
    add(label+".git",h.git_blob===pin.git_blob,{expected:pin.git_blob,actual:h.git_blob});
    add(label+".bytes",h.bytes===pin.bytes,{expected:pin.bytes,actual:h.bytes});
    add(label+".sha256",h.sha256===pin.sha256,{expected:pin.sha256,actual:h.sha256});
  };
  add("status.source_only",api.status==="SOURCE_COMPLETE_UNCOMPILED_AUTHOR_PACKET_OUTSIDE_NATIVE64");
  add("execution.none",Object.values(api.execution).every(x=>x===false));
  add("review.not_independent",api.independence.author_review_only===true&&api.independence.full_pair_peer==="PENDING_NOT_ASSERTED");
  add("subjects.two",api.subjects.length===2);
  const sources=new Map(api.whole_sources.map(s=>[s.module,s]));
  const nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
  const selected=new Map(selection.subjects.map(s=>[s.module,s]));
  const all=api.retained_defining_contracts.concat(api.own_declarations);
  const keyed=new Map(all.map(d=>[d.module+"::"+d.qualified_name,d]));
  add("declarations.unique",keyed.size===all.length);
  let auditCount=0;
  for(const s of api.subjects){
    identity(s.full_source,s.source,s.module+".source");
    add(s.module+".whole_match",sources.get(s.module)?.full_source===s.full_source);
    const imports=[...s.full_source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
    const opts=[...s.full_source.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
    const audits=[...s.full_source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[0]);
    add(s.module+".imports",same(imports,s.imports));
    add(s.module+".options",same(opts,s.options));
    add(s.module+".audit_order",same(audits,s.ordered_audits.map(a=>a.command)));
    add(s.module+".audit_names",same(s.expected_printed_names,s.ordered_audits.map(a=>a.qualified_name)));
    add(s.module+".no_escape",!/(^|\n)\s*(axiom\s|sorry\b|admit\b|#eval\b|native_decide\b|run_tac\b)/m.test(s.full_source));
    add(s.module+".no_by_contra",!/\bby_contra\b/.test(s.full_source));
    for(const a of s.ordered_audits){
      const d=keyed.get(s.module+"::"+a.qualified_name);
      add(a.qualified_name+".public_audit",!!d&&d.visibility==="public");
      add(a.qualified_name+".audit_command",a.command==="#print axioms "+a.name);
    }
    auditCount+=s.ordered_audits.length;
  }
  add("audits.nine",auditCount===9&&api.counts.ordered_audits===9);
  add("pure.root_exact",api.subjects[0].full_source===rootHandoff.full_source);
  add("pure.corrected_pin",api.subjects[0].source.git_blob==="89042a7531d7d0937decee44c0829dc57500082f");
  const actual=api.subjects[1].full_source;
  add("partial.prefix_unchanged",actual.slice(0,inverse.partial_completion.unchanged_prefix_utf16)===inverse.partial_completion.old_full_source.slice(0,inverse.partial_completion.unchanged_prefix_utf16));
  add("partial.new_suffix_exact",actual.slice(inverse.partial_completion.unchanged_prefix_utf16)===inverse.partial_completion.new_suffix);
  const restored=actual.slice(0,inverse.partial_completion.unchanged_prefix_utf16)+inverse.partial_completion.reverse.with_exact;
  add("partial.reverse_exact",restored===inverse.partial_completion.old_full_source);
  identity(restored,inverse.partial_completion.old,"partial.restore");
  for(const addn of inverse.additions){
    const s=api.subjects.find(s=>s.module===addn.module);
    add(addn.module+".addition_full",s?.full_source===addn.full_source);
    add(addn.module+".inverse_remove_exact",addn.inverse.operation==="REMOVE_NEW_MODULE_EXACT_CONTENT"&&same(addn.source,addn.inverse.source));
  }
  for(const s of api.whole_sources){
    identity(s.full_source,s.source,s.module+".whole");
    const n=nodes.get(s.module);
    add(s.module+".current_node",!!n&&same(n.source,s.source));
    add(s.module+".literal_imports",same([...s.full_source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),s.imports));
    add(s.module+".node_imports",same(n?.imports,s.imports));
  }
  for(const d of all){
    const label=d.module+"::"+d.qualified_name;
    const s=sources.get(d.module);
    add(label+".source",!!s&&same(s.source,d.source));
    add(label+".complete_body",!!s&&s.full_source.includes(d.full_declaration));
    add(label+".exact_offset",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
    add(label+".type_prefix",d.full_declaration.startsWith(d.full_type));
    identity(d.full_declaration,d.declaration_identity,label+".body");
  }
  for(const d of api.direct_contracts){
    const exact=keyed.get(d.module+"::"+d.qualified_name);
    add("direct."+d.qualified_name,!!exact&&same(exact,d));
  }
  for(const d of api.own_bridge_contracts){
    add("bridge."+d.qualified_name,api.own_declarations.some(x=>same(x,d)));
  }
  const edgeKeys=new Set(api.current_boundary.edges.map(e=>e.from+"->"+e.to));
  add("graph.nodes_unique",nodes.size===api.current_boundary.nodes.length);
  add("graph.edges_unique",edgeKeys.size===api.current_boundary.edges.length);
  add("graph.no_missing",api.current_boundary.missing.length===0);
  add("graph.no_cycles",api.current_boundary.cycles.length===0);
  const order=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
  const statuses={};let project=0,sdk=0;
  for(const n of api.current_boundary.nodes){
    statuses[n.status]=(statuses[n.status]||0)+1;
    add("node."+n.module+".identity",/^[0-9a-f]{40}$/.test(n.source.git_blob)&&/^[0-9a-f]{64}$/.test(n.source.sha256)&&n.source.bytes>0);
    if(n.status==="FROZEN_NATIVE63_SOURCE_OUTCOME_UNKNOWN"){
      const row=selected.get(n.module);
      add("node."+n.module+".selected_identity",!!row&&same(row.source,n.source));
      add("node."+n.module+".selected_imports",!!row&&same(row.imports,n.imports));
      add("node."+n.module+".selected_index",!!row&&row.index===n.current_selection.index);
      add("node."+n.module+".pending_body_complete",sources.has(n.module));
    } else if(n.status==="ACCEPTED1073_RESTORE_ONLY"){
      add("node."+n.module+".accepted_registry",n.authority?.git_blob===api.current_boundary.canonical.registry.git_blob);
      add("node."+n.module+".accepted_object",!!n.accepted_object?.sha256&&n.accepted_object.bytes>0);
    } else {
      add("node."+n.module+".only_own_pending",api.subjects.some(s=>s.module===n.module)&&n.status==="SOURCE_ONLY_OWN_UNCOMPILED_OUTSIDE_NATIVE64");
    }
    for(const im of n.imports)add("node."+n.module+".edge."+im,edgeKeys.has(n.module+"->"+im));
  }
  for(const e of api.current_boundary.edges){
    add("edge."+e.from+"."+e.to+".source",nodes.has(e.from));
    if(e.kind==="project"){project++;add("edge."+e.from+"."+e.to+".target",nodes.has(e.to));add("edge."+e.from+"."+e.to+".topological",order.get(e.to)<order.get(e.from));}
    else {sdk++;add("edge."+e.from+"."+e.to+".sdk_exact",e.kind==="sdk"&&["Std","Lean"].includes(e.to));}
  }
  add("graph.status_counts",same(statuses,api.current_boundary.status_counts));
  add("graph.module_count",nodes.size===api.counts.recursive_modules);
  add("graph.project_count",project===api.counts.project_import_edges);
  add("graph.sdk_count",sdk===api.counts.sdk_import_edges);
  add("selection.canonical_registry",selection.accepted_provider_registry.git_blob===api.current_boundary.canonical.registry.git_blob);
  add("selection.canonical_consumed",selection.cumulative_consumption.git_blob===api.current_boundary.canonical.consumed.git_blob);
  for(const alias of api.direct_private_helper_bindings){
    add("alias."+alias.alias+".binding_literal",sources.get(alias.binding_module)?.full_source.includes(alias.full_binding));
    add("alias."+alias.alias+".target_literal",sources.get(alias.target_module)?.full_source.includes(alias.target_declaration.full_declaration));
    add("alias."+alias.alias+".use_literal",actual.includes(alias.local_declaration.full_declaration));
    add("alias."+alias.alias+".target_source",same(sources.get(alias.target_module)?.source,alias.target_source));
    add("alias."+alias.alias+".binding_source",same(sources.get(alias.binding_module)?.source,alias.binding_source));
    for(let i=1;i<alias.import_route.length;i++)add("alias."+alias.alias+".route."+i,nodes.get(alias.import_route[i-1])?.imports.includes(alias.import_route[i]));
  }
  for(const c of api.current_binding_overlay.source_bindings){
    identity(c.historical_complete_source,c.historical_source,c.module+".historical");
    identity(c.current_complete_source,c.current_source,c.module+".current");
    add(c.module+".historical_parent_graph",parentApi.current_boundary.nodes.some(n=>n.module===c.module&&same(n.source,c.historical_source)));
    add(c.module+".current_graph",same(nodes.get(c.module)?.source,c.current_source));
  }
  for(const c of api.current_binding_overlay.type_extractions){
    const d=keyed.get(c.module+"::"+c.name);
    add("type."+c.name+".full_body",d?.full_declaration===c.full_declaration);
    add("type."+c.name+".new_exact",d?.full_type===c.new_type);
    add("type."+c.name+".source_unchanged",same(d?.source,c.source));
    const inv=api.current_binding_overlay.inverse.type_extractions.find(x=>x.module===c.module&&x.name===c.name);
    add("type."+c.name+".inverse",inv?.from_exact===c.new_type&&inv?.to_exact===c.old_type);
  }
  const expected=[[75,7,7],[76,7,6],[77,6,6],[78,6,6],[79,6,6],[0,6,5],[1,5,5],[2,5,5],[3,5,5],[4,5,4]];
  add("transport.depths",same(api.physical_transport.cuts.map(c=>[c.s,c.k,c.r]),expected));
  add("transport.distinct_times",new Set(api.physical_transport.cuts.map(c=>c.base+"/"+c.s)).size===10);
  for(const c of api.physical_transport.cuts){
    add("transport.cut."+c.tag,actual.includes("cut"+c.tag+" : "+c.v+".val=H rows "+c.base+" "+c.s+" "+c.k));
    add("transport.cut_change."+c.tag,actual.includes("change "+c.v+".val=H rows "+c.base+" "+c.s+" "+c.k+" at cut"+c.tag));
    add("transport.model."+c.tag,actual.includes(c.q+" : (Q rows "+(c.targetbase||c.base)+" "+c.target+").take "+c.r+"="+c.model));
    add("transport.forward_retained."+c.tag,actual.includes(c.f+" := out"+c.tag));
    add("transport.model_retained."+c.tag,actual.includes(c.q+" := "+c.q));
    add("transport.length."+c.tag,actual.includes("have "+c.len+" : ("+c.model+").length="+c.r));
  }
  add("transport.phase79_exact",actual.includes("ActualPrefixForward.partial_edge_forward 79 _ _ I79.val edge79"));
  add("transport.next_base_allowed",actual.includes("have hbnext := nextBase_allowed base hb"));
  add("transport.no_extra_public_premise",api.original_caller.new_public_width_or_carry_premises===false);
  add("transport.full105_count",api.original_caller.ordered_witnesses.length===105);
  add("transport.same_early_depth",api.original_caller.same_prior_chain[12].name==="W20ScalarT240.Terminal0SixOneFifth.OriginalProfile");
  add("transport.same_return_depth",api.original_caller.same_prior_chain[14].name==="W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextFifteen.OriginalProfile");
  add("transport.early_exact_projection",actual.includes("old"+".prior".repeat(12)+".fifth"));
  add("transport.return_exact_projection",actual.includes("old"+".prior".repeat(14)+".incoming"));
  for(const [fresh,old,cut]of [["I75","j75","75"],["I76","j76","76"],["I77","j77","77"]]){
    add("transport.same_cut."+cut,actual.includes("have join"+cut+" : "+fresh+"="+old+" := by\n      apply Fin.ext\n      exact transport.cut"+cut+".trans futurecol.prior.J"+cut+"cut.symm"));
  }
  add("gate.next0",actual.includes("crop_model _ _ 5 4 (by decide) early.source5"));
  add("gate.next2_prefix",actual.includes("crop_model _ _ 4 3 (by decide) early.phase2"));
  add("gate.next2_menu",actual.includes("rw [←early.pvalue]\n    exact early.phase2_choice"));
  add("gate.next5_prefix",actual.includes("crop_model _ _ 3 2 (by decide) returning.future.entry"));
  add("gate.next5_menu",actual.includes("rw [value]\n    exact returning.phase5_values"));
  add("gate.certificate_same_tuple",actual.includes("eight_return_certificate I75 I76 I77 I78 I79 K0 K1 K2 K3 K4 gates"));
  add("result.same_p2",actual.includes("early.pvalue.trans pvalue"));
  add("result.same_z0",actual.includes("early.zvalue.trans zvalue"));
  add("result.no_wrong_n0_threecover",!actual.includes("∈[4,5,6]"));
  add("counterexample.retained",api.subjects[0].full_source.includes("theorem projection_counterexample"));
  add("counterexample.n7",api.subjects[0].full_source.includes("(row0 1 0 0 0 1).getD 5 0=7"));
  add("sdk.length_drop",sdkSource.includes("theorem length_drop :"));
  add("sdk.take_length",sdkSource.includes("theorem take_length {l : List α} : l.take l.length = l"));
  add("counts.whole_sources",api.counts.whole_sources===sources.size);
  add("counts.own_declarations",api.counts.own_declarations===api.own_declarations.length);
  add("counts.retained",api.counts.retained_contracts===api.retained_defining_contracts.length);
  add("counts.inclusive",api.counts.inclusive_contracts===all.length);
  add("counts.direct",api.counts.direct_contracts===api.direct_contracts.length);
  return {schema:"P196_SIX_EIGHT_LATE_RETURN_AUTHOR_STATIC_CHECKS_V1",status:"AUTHOR_STATIC_ONLY_NOT_LEAN_ACCEPTANCE",checks,checks_count:checks.length,findings:checks.filter(c=>!c.ok),execution:{lean:false,source:false,provider:false,certificate:false,classifier:false,native:false,controller:false,workflow:false,ref:false}};
}
