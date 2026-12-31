
return function verifyFourPairs(api,ctx,P,parse){
  const checks=[];
  const ck=(name,ok,detail)=>checks.push({name,ok:Boolean(ok),...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const whole=new Map(api.whole_sources.map(x=>[x.module,x]));
  const nodes=new Map(api.current_boundary.nodes.map(x=>[x.module,x]));
  const registry=new Map(ctx.registry.map(x=>[x.module,x]));
  const selected=new Map(ctx.selection.subjects.map(x=>[x.module,x]));
  const consumed=new Set(ctx.ledger.consumed_source_ids);
  const ownModules=new Set(api.subjects.map(x=>x.module));
  const parsed=new Map();
  ck("subject_count",api.subjects.length===3);
  ck("whole_unique",whole.size===api.whole_sources.length);
  ck("node_unique",nodes.size===api.current_boundary.nodes.length);
  for(const s of api.whole_sources){
    ck("whole_hash:"+s.module,pinEq(P.textPin(s.full_source),s.source));
    const p=parse(s.full_source,s.module,s.source,P);parsed.set(s.module,p);
    ck("whole_imports:"+s.module,eq(p.imports,s.imports));
    ck("whole_current_node:"+s.module,pinEq(nodes.get(s.module)?.source,s.source));
  }
  for(const s of api.subjects){
    const p=parsed.get(s.module);
    ck("subject_whole:"+s.module,whole.get(s.module)?.full_source===s.full_source);
    ck("subject_hash:"+s.module,pinEq(P.textPin(s.full_source),s.source));
    ck("subject_imports:"+s.module,eq(p.imports,s.imports));
    ck("subject_options:"+s.module,eq(p.options,s.options));
    ck("subject_audit_order:"+s.module,eq(p.audits,s.ordered_audits));
    ck("subject_printed_names:"+s.module,eq(p.audits.map(x=>x.qualified_name),s.expected_printed_names));
    ck("subject_not_consumed:"+s.module,!consumed.has(s.source.git_blob));
    ck("subject_not_accepted:"+s.module,!registry.has(s.module));
    ck("subject_not_selected65:"+s.module,!selected.has(s.module));
    ck("subject_trust_boundary:"+s.module,!/\b(sorry|admit|native_decide|unsafe|run_tac)\b/.test(s.full_source));
    ck("subject_no_literal_newline_escape:"+s.module,!s.full_source.includes("\\n"));
    for(const a of p.audits){
      const d=p.declarations.find(d=>d.name===a.name);
      ck("audit_defined:"+s.module+":"+a.name,Boolean(d));
      ck("audit_public:"+s.module+":"+a.name,d?.visibility==="public");
    }
  }
  for(const d of api.own_declarations.concat(api.retained_defining_contracts)){
    const w=whole.get(d.module),key=d.module+":"+d.name+":"+d.source_start_utf16;
    ck("decl_whole:"+key,Boolean(w));
    if(!w)continue;
    ck("decl_source:"+key,pinEq(w.source,d.source));
    ck("decl_span:"+key,w.full_source.startsWith(d.full_declaration,d.source_start_utf16));
    ck("decl_body_hash:"+key,pinEq(P.textPin(d.full_declaration),d.declaration_identity));
    ck("decl_type_prefix:"+key,d.full_declaration.startsWith(d.full_type));
    if(d.qualified_name){
      const exact=parsed.get(d.module).declarations.find(x=>x.qualified_name===d.qualified_name);
      ck("decl_type_complete:"+key,exact&&exact.full_type===d.full_type);
    }
  }
  const edgeSet=new Set(api.current_boundary.edges.map(e=>e.from+"|"+e.to+"|"+e.kind));
  ck("edges_unique",edgeSet.size===api.current_boundary.edges.length);
  for(const n of api.current_boundary.nodes){
    for(const imp of n.imports)ck("edge_present:"+n.module+"->"+imp,edgeSet.has(n.module+"|"+imp+"|"+(imp.startsWith("P196.")?"project":"sdk")));
    if(n.status==="ACCEPTED1084_RESTORE_ONLY"){
      const a=registry.get(n.module);
      ck("accepted_source:"+n.module,pinEq(a?.source,n.source));
      ck("accepted_imports:"+n.module,eq(a?.imports,n.imports));
      ck("accepted_object:"+n.module,eq(a?.object,n.accepted_object)||Boolean(a?.object&&n.accepted_object&&a.object.bytes===n.accepted_object.bytes&&a.object.sha256===n.accepted_object.sha256));
    }else if(n.status==="SELECTED_NATIVE65_NO_OUTCOME_ASSERTED"){
      const a=selected.get(n.module);
      ck("selected_source:"+n.module,pinEq(a?.source,n.source));
      ck("selected_imports:"+n.module,eq(a?.imports,n.imports));
    }else{
      ck("source_only_qualification:"+n.module,n.status.startsWith("SOURCE_ONLY_"));
      ck("source_only_whole:"+n.module,whole.has(n.module));
    }
  }
  for(const e of api.current_boundary.edges){
    ck("edge_from:"+e.from+"->"+e.to,nodes.has(e.from));
    ck("edge_declared:"+e.from+"->"+e.to,nodes.get(e.from)?.imports.includes(e.to));
    ck("edge_target:"+e.from+"->"+e.to,e.kind==="project"?nodes.has(e.to):["Std","Lean"].includes(e.to));
  }
  const topo=api.current_boundary.topological_modules,pos=new Map(topo.map((x,i)=>[x,i]));
  for(const e of api.current_boundary.edges.filter(x=>x.kind==="project"))ck("topological:"+e.from+"->"+e.to,pos.get(e.to)<pos.get(e.from));
  ck("closure_no_missing",api.current_boundary.missing.length===0);
  ck("closure_no_cycles",api.current_boundary.cycles.length===0);
  ck("closure_no_unreachable",api.current_boundary.unreachable.length===0);
  for(const old of ctx.parent.current_boundary.nodes){
    const cur=nodes.get(old.module);
    ck("parent_source_preserved:"+old.module,pinEq(cur?.source,old.source));
    ck("parent_imports_preserved:"+old.module,eq(cur?.imports,old.imports));
  }
  for(const b of api.direct_private_helper_bindings){
    const use=whole.get(b.use_module),binding=whole.get(b.binding_module),target=whole.get(b.target_module);
    ck("private_local:"+b.alias,use?.full_source.includes(b.local_declaration.full_declaration));
    ck("private_binding:"+b.alias,binding?.full_source.includes(b.full_binding));
    ck("private_target:"+b.alias,target?.full_source.includes(b.target_declaration.full_declaration));
    ck("private_source:"+b.alias,pinEq(use?.source,b.use_source)&&pinEq(binding?.source,b.binding_source)&&pinEq(target?.source,b.target_source));
    for(const route of [b.import_route,b.target_import_route])for(let i=1;i<route.length;i++)ck("private_route:"+b.alias+":"+i+":"+route[0],nodes.get(route[i-1])?.imports.includes(route[i]));
  }
  for(const b of api.public_alias_bindings){
    ck("public_alias_local:"+b.alias,whole.get(b.local_declaration.module)?.full_source.includes(b.local_declaration.full_declaration));
    ck("public_alias_target:"+b.alias,whole.get(b.target_declaration.module)?.full_source.includes(b.target_declaration.full_declaration));
    for(let i=1;i<b.import_route.length;i++)ck("public_alias_route:"+b.alias+":"+i,nodes.get(b.import_route[i-1])?.imports.includes(b.import_route[i]));
  }
  for(const d of api.direct_defining_contracts){
    ck("direct_whole:"+d.qualified_name,whole.get(d.module)?.full_source.startsWith(d.full_declaration,d.source_start_utf16));
    ck("direct_type:"+d.qualified_name,parsed.get(d.module)?.declarations.find(x=>x.qualified_name===d.qualified_name)?.full_type===d.full_type);
  }
  const actual=api.subjects.find(x=>x.module.endsWith("FourPairsActual")),raw=actual.full_source;
  const p=parsed.get(actual.module),get=n=>p.declarations.find(x=>x.name===n);
  const parentOriginal=ctx.parent.own_declarations.find(x=>x.name==="OriginalProfile"&&x.module.endsWith("SevenTwoActual"));
  const header=d=>d.full_declaration.slice(0,d.full_declaration.indexOf(": Prop where"));
  ck("original105_header_exact",header(get("OriginalProfile"))===header(parentOriginal));
  ck("original105_order",eq(api.original_caller.ordered_witnesses,ctx.parent.original_caller.ordered_witnesses)&&api.original_caller.ordered_witnesses.length===105);
  ck("original_hypotheses_exact",eq(api.original_caller.unchanged_hypotheses,ctx.parent.original_caller.unchanged_hypotheses));
  ck("only_existing_guard",eq(api.original_caller.conditional_guards,ctx.parent.original_caller.conditional_guards.slice(0,5)));
  ck("same_prior_full",raw.includes("prior : Terminal5TenEightSevenTwo.OriginalProfile "+ctx.original_args));
  ck("same_high_history",raw.includes("old.prior.prior.third_eight six seven eight height75 nine"));
  ck("internal_width7",raw.includes("have hw7 : 7≤width := history.prior.prior.width_seven"));
  ck("public_original_no_width_premise",!api.original_caller.public_profile_type.includes("(hw")&&!api.original_caller.public_values_type.includes("(hw"));
  ck("same_early_depth17",raw.includes("profile"+".prior".repeat(17)+".fifth"));
  ck("same_source_fourth_fifth",raw.includes("wvalue : w=(Q rows base 5).getD 3 0")&&raw.includes("xvalue : x.val=(Q rows base 5).getD 4 0"));
  ck("accepted11_bound_direct",raw.includes("Terminal11SixFourth.caps_phase11_six_fourth_bound\n    width rows hc base hb q11"));
  ck("same11_getD_join",raw.includes("have at11 := take_value _ _ 4 3 (by decide) tr.q11")&&raw.includes("rw [←at11]"));
  const phases=[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],depths=[7,7,7,7,6,6,6,6,5,5,5,5,4,4,4,4],outs=[7,7,7,6,6,6,6,5,5,5,5,4,4,4,4,3],bits=["A","B","C","D","E","F","G","J","K","L","M","N","O","P","R","S"];
  ck("deep_phases",eq(api.physical_columns.deep.phases,phases));
  ck("deep_depths",eq(api.physical_columns.deep.source_depths,depths));
  ck("deep_outputs",eq(api.physical_columns.deep.target_depths,outs));
  for(let i=0;i<16;i++){
    const t=phases[i],k=depths[i],n=outs[i],bit=bits[i];
    ck("deep_cut:"+t,raw.includes("cut"+t+" : "+bit+".val=H rows base "+t+" "+k));
    ck("deep_call:"+t,raw.includes("width rows hc base hb "+t+" "+k+" "+n+" (by decide) (by decide) hw"+k+" (by decide)"));
    ck("deep_forward:"+t,raw.includes("forward"+t+" : (Q rows base "+(t+1)+").take "+n+"=\n    (step "+t+" ((Q rows base "+t+").take "+k+") "+bit+".val).take "+n));
    ck("deep_row:"+t,raw.includes("q"+(t+1)+" : (Q rows base "+(t+1)+").take "+n+"="));
  }
  const cbits=["a","b","c","d","e","f"],cd=[5,5,5,5,4,4],co=[5,5,5,4,4,4];
  for(let i=0;i<6;i++){
    ck("coarse_cut:"+i,raw.includes("cut"+(5+i)+" : "+cbits[i]+".val=H rows base "+(5+i)+" "+cd[i]));
    ck("coarse_call:"+i,raw.includes("width rows hc base hb "+(5+i)+" "+cd[i]+" "+co[i]+" (by decide) (by decide) hw"+cd[i]+" (by decide)"));
  }
  ck("no_cut_identification",api.physical_columns.coarse.qualification.includes("separate"));
  ck("same_three_branch_composition",raw.includes("three_branches_impossible w x y z A B C D E F G J K L M N O P R S branch g5 g9 g13 g17"));
  ck("prior_four_preserved",raw.includes("old.prior.fifth_four_excluded six seven eight height75 nine"));
  ck("prior_seven_two_preserved",raw.includes("old.seven_two_excluded six seven eight height75 nine"));
  ck("four_pairs_exact",eq(api.results.pair_cover,[[6,1],[6,6],[7,1],[7,5]]));
  ck("coarse_abstract_combination",raw.includes("Terminal5TenEightFifthCover.four_pairs_of_exclusions w x.val cover"));
  ck("late_rigid_same_base",raw.includes("Terminal21RigidFuture.caps_phase21_to24_rigid width rows hc base hb"));
  ck("late_heads_reused",raw.includes("Terminal5TenEightSevenTwo.caps_late_head_prefixes"));
  ck("all_gates_actual_only",raw.includes("profile_deep_gates width rows hc base hb"));
  ck("no_native_in_actual",!/\b(?:native_decide|decide\s*\+kernel)\b/.test(raw));
  ck("identifier_normalized",raw.includes("cut7,selected_rows,future")&&!raw.includes("cut7,cases,future"));
  ck("inverse_current_exact",ctx.inverse.forward[0].full_text===raw&&pinEq(ctx.inverse.after,actual.source)&&pinEq(ctx.inverse.reverse[0].expected,actual.source));
  ck("partial_preserved",raw.startsWith(ctx.partial.slice(0,ctx.partial.lastIndexOf("\nend "))));
  let restored=ctx.identifier_delta.full_after;
  for(const op of ctx.identifier_delta.reverse_operations){ck("identifier_reverse_unique:"+op.before,restored.split(op.before).length===2);restored=restored.replace(op.before,op.after);}
  ck("identifier_reverse_exact",restored===ctx.identifier_delta.full_before);
  ck("identifier_current_exact",ctx.identifier_delta.full_after===raw);
  ck("composed_pure_current_exact",api.subjects[0].full_source===ctx.three_source);
  ck("coarse_pure_current_exact",api.subjects[1].full_source===ctx.coarse_source);
  ck("root_source_peer_binding",pinEq(ctx.three_peer.source,api.subjects[0].source)&&ctx.three_peer.open_findings===0&&ctx.three_peer.lean_compiled===false);
  ck("parent_actual_peer_closed",api.parent.actual_peer_status==="CLOSED_SOURCE_ONLY_NO_ACCEPTANCE");
  ck("own_counts",api.counts.own_declarations===api.own_declarations.length&&api.counts.own_sources===api.subjects.length);
  ck("own_bytes",api.counts.own_source_bytes===api.subjects.reduce((n,x)=>n+x.source.bytes,0));
  ck("audit_count",api.counts.ordered_audits===api.subjects.reduce((n,x)=>n+x.ordered_audits.length,0)&&api.counts.ordered_audits===26);
  ck("contract_count",api.counts.retained_contracts===api.retained_defining_contracts.length);
  ck("edge_counts",api.counts.project_edges===api.current_boundary.edges.filter(x=>x.kind==="project").length&&api.counts.sdk_edges===api.current_boundary.edges.filter(x=>x.kind==="sdk").length);
  ck("source_only_execution",Object.values(api.execution).every(x=>x===0));
  return {schema:"P196_THIRD8_FOUR_PAIRS_STATIC_CHECKS_V1",scope:"Text/source/identity/caller/import checks only; no Lean or certificate evaluation.",checks,total:checks.length,failures:checks.filter(x=>!x.ok),topics:api.bounded_topics.length};
}
