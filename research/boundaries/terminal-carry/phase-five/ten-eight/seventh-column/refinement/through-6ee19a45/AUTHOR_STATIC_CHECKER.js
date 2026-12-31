function checkSeventhPair(api,parent,pure,inverse,registry,selection,H,parse){
  const checks=[];
  const add=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok&&detail!==undefined?{detail}: {})});
  const eq=(id,x,y)=>add(id,H.equal(x,y),!H.equal(x,y)?{actual:x,expected:y}:undefined);
  const pin=x=>x?{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}:null;
  const declKey=d=>d.module+"|"+d.name;
  const all=[...api.own_declarations,...api.retained_defining_contracts];
  const catalog=new Map(all.map(d=>[declKey(d),d]));
  const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
  const nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
  const parsedModules=new Map();
  eq("own-sources",api.subjects.length,2);
  eq("own-declarations",api.own_declarations.length,60);
  eq("retained-declarations",api.retained_defining_contracts.length,1421);
  eq("whole-sources",api.whole_sources.length,101);
  eq("unique-declarations",catalog.size,all.length);
  for(const s of api.whole_sources){
    eq("whole-pin:"+s.module,H.textPin(s.full_source),pin(s.source));
    const parsed=parse(s.full_source,s.module,s.source,H);parsedModules.set(s.module,parsed);
    eq("whole-imports:"+s.module,parsed.imports,s.imports);
    eq("whole-node-source:"+s.module,pin(nodes.get(s.module)?.source),pin(s.source));
  }
  for(const d of all){
    const s=whole.get(d.module),key=declKey(d);
    add("decl-whole:"+key,!!s);
    if(!s)continue;
    eq("decl-source:"+key,pin(d.source),pin(s.source));
    eq("decl-hash:"+key,H.textPin(d.full_declaration),pin(d.declaration_identity));
    add("decl-body:"+key,s.full_source.includes(d.full_declaration));
    add("decl-type-prefix:"+key,d.full_declaration.startsWith(d.full_type));
    add("decl-offset-present:"+key,Number.isInteger(d.source_start_utf16));
    if(Number.isInteger(d.source_start_utf16))
      eq("decl-offset:"+key,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length),d.full_declaration);
    if(d.kind!=="instance"){
      const candidates=parsedModules.get(d.module).declarations.filter(x=>x.name===d.name);
      eq("decl-fresh-count:"+key,candidates.length,1);
      if(candidates.length===1)eq("decl-fresh-type:"+key,candidates[0].full_type,d.full_type);
    }
  }
  for(const d of [...parent.own_declarations,...parent.retained_defining_contracts])
    eq("parent-contract-exact:"+declKey(d),catalog.get(declKey(d)),d);
  for(const d of pure.own_declarations)eq("pure-contract-exact:"+declKey(d),catalog.get(declKey(d)),d);
  for(const s of parent.whole_sources)eq("parent-whole-exact:"+s.module,whole.get(s.module),s);
  for(const s of api.subjects){
    const p=parsedModules.get(s.module);
    eq("subject-whole:"+s.module,s.full_source,whole.get(s.module).full_source);
    eq("subject-pin:"+s.module,H.textPin(s.full_source),pin(s.source));
    eq("subject-imports:"+s.module,p.imports,s.imports);
    eq("subject-options:"+s.module,p.options,s.options);
    eq("subject-audit-order:"+s.module,p.audits.map(a=>a.command),s.ordered_audits);
    eq("subject-audit-labels:"+s.module,p.audits.map(a=>a.qualified_name),s.expected_printed_names);
    eq("subject-audit-metadata:"+s.module,s.audits.map(a=>a.expected_output_name),s.expected_printed_names);
    for(const audit of s.audits){
      const d=catalog.get(s.module+"|"+audit.name);
      add("audit-defined:"+audit.qualified_name,!!d);
      if(d){eq("audit-visible:"+audit.qualified_name,d.visibility,"public");eq("audit-name:"+audit.qualified_name,d.qualified_name,audit.expected_output_name);}
    }
    add("no-admissions:"+s.module,!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.full_source.replace(/^#print axioms .*$/gm,"")));
  }
  eq("addition-pin",pin(inverse.current),pin(api.subjects[1].source));
  eq("addition-body",inverse.addition.full_after,api.subjects[1].full_source);
  eq("addition-before",inverse.addition.before,null);
  eq("existing-mutations",inverse.existing_sources_modified,0);
  const op=inverse.development.operation,old=inverse.development.full_before,current=inverse.addition.full_after;
  eq("partial-pin",H.textPin(old),pin(inverse.saved_partial));
  eq("development-forward",old.slice(0,op.offset_utf16)+op.after+old.slice(op.offset_utf16+op.before.length),current);
  eq("development-reverse",current.slice(0,op.offset_utf16)+op.before+current.slice(op.offset_utf16+op.after.length),old);
  for(const d of api.direct_defining_contracts)eq("direct-contract:"+declKey(d),catalog.get(declKey(d)),d);
  for(const b of api.direct_private_helper_bindings){
    eq("alias-use",pin(b.use_source),pin(whole.get(b.use_module).source));
    eq("alias-local",catalog.get(declKey(b.local_declaration)),b.local_declaration);
    eq("alias-target",catalog.get(declKey(b.target_declaration)),b.target_declaration);
    add("alias-binding-body",whole.get(b.binding_module).full_source.includes(b.full_binding));
    eq("alias-binding-source",pin(whole.get(b.binding_module).source),pin(b.binding_source));
    eq("alias-target-source",pin(whole.get(b.target_module).source),pin(b.target_source));
    for(const [label,route]of [["binding",b.import_route],["target",b.target_import_route]]){
      eq("alias-route-start:"+label,route[0],b.use_module);
      for(let i=0;i+1<route.length;i++)add("alias-route-edge:"+label+":"+i,nodes.get(route[i])?.imports.includes(route[i+1]));
    }
  }
  eq("no-new-public-alias",api.public_alias_bindings.length,0);
  const edgeKeys=new Set(api.current_boundary.edges.map(e=>e.from+"|"+e.to+"|"+e.kind));
  eq("edge-unique",edgeKeys.size,api.current_boundary.edges.length);
  const reg=new Map(registry.map(x=>[x.module,x]));
  const sel=new Map(selection.subjects.map(x=>[x.module,x]));
  for(const n of api.current_boundary.nodes){
    for(const dep of n.imports){
      const kind=dep.startsWith("P196.")?"project":"sdk";
      add("node-edge:"+n.module+"->"+dep,edgeKeys.has(n.module+"|"+dep+"|"+kind));
      add("node-target:"+n.module+"->"+dep,kind==="sdk"?api.current_boundary.sdk_modules.includes(dep):nodes.has(dep));
    }
    if(n.status==="ACCEPTED1084_RESTORE_ONLY"){
      const r=reg.get(n.module);add("accepted-module:"+n.module,!!r);
      if(r){eq("accepted-source:"+n.module,pin(n.source),pin(r.source));eq("accepted-imports:"+n.module,n.imports,r.imports);}
    }
    if(n.status==="SELECTED_NATIVE66_NO_PER_SOURCE_OUTCOME_OR_ADOPTION_ASSERTED"){
      const s=sel.get(n.module);add("selected-module:"+n.module,!!s);
      if(s)eq("selected-source:"+n.module,pin(n.source),pin(s.source));
    }
  }
  for(const e of api.current_boundary.edges)add("edge-in-imports:"+e.from+"->"+e.to,nodes.get(e.from)?.imports.includes(e.to));
  const topo=api.current_boundary.topological_modules,topos=new Map(topo.map((m,i)=>[m,i]));
  eq("topology-unique",topos.size,nodes.size);
  for(const e of api.current_boundary.edges)if(e.kind==="project")add("topology-order:"+e.from+"->"+e.to,topos.get(e.to)<topos.get(e.from));
  const reachable=new Set();function walk(m){if(reachable.has(m))return;reachable.add(m);for(const d of nodes.get(m)?.imports||[])if(nodes.has(d))walk(d);}
  for(const s of api.subjects)walk(s.module);
  eq("graph-reachable",reachable.size,nodes.size);
  eq("graph-project-nodes",nodes.size,603);
  eq("graph-project-edges",api.current_boundary.edges.filter(e=>e.kind==="project").length,1261);
  eq("graph-sdk-edges",api.current_boundary.edges.filter(e=>e.kind==="sdk").length,31);
  eq("graph-missing",api.current_boundary.missing,[]);
  eq("graph-cycles",api.current_boundary.cycles,[]);
  for(const s of parent.current_boundary.nodes){
    const n=nodes.get(s.module);eq("parent-node-source:"+s.module,pin(n.source),pin(s.source));eq("parent-node-imports:"+s.module,n.imports,s.imports);
  }
  const am=api.subjects[1].module,pm=api.subjects[0].module,ar=api.subjects[1].full_source;
  const own=n=>catalog.get(am+"|"+n);
  const d=own("profile_gates").full_declaration;
  add("same-parent-deep",d.includes("old.prior.deep old.prior.prior_values"));
  add("same-shallow11",d.includes("take_value _ _ 5 3 (by decide) old.columns.q11"));
  add("same-deep11",d.includes("take_value _ _ 6 3 (by decide) old.prior.deep.q11"));
  add("same-bound11",d.includes("exact old.gates.2.1.2.2.1"));
  add("same19",d.includes("old.common_future.2.2.1"));
  add("same20",d.includes("old.common_future.2.2.2"));
  add("crop19",d.includes("crop_model _ _ 4 3 (by decide) old.prior.deep.q19"));
  add("crop20",d.includes("crop_model _ _ 4 3 (by decide) old.prior.deep.q20"));
  add("gate9-five-conjuncts",d.includes("g9.1,g9.2.1,bound11,g9.2.2.1,g9.2.2.2"));
  add("gate17-four-conjuncts",d.includes("g17.1,model19,model20,g17.2.2.2"));
  for(let i=5;i<=21;i++){
    const a=catalog.get(pm+"|row"+i),b=catalog.get("P196.W20ScalarT240.Terminal5TenEightThreeBranchesAlgebra|row"+i);
    eq("same-row-model:"+i,a.full_declaration.trim(),b.full_declaration.trim());
  }
  const deepBits="A B C D E F G J K L M N O P R S".split(" "),coarseBits="a b c d e f".split(" "),sixBits=Array.from({length:16},(_,i)=>"L"+(5+i));
  eq("same16-deep-bits",api.physical_columns.reused_deep.bits,deepBits);
  eq("same6-coarse-bits",api.physical_columns.retained_coarse.bits,coarseBits);
  eq("same16-sixth-bits",api.physical_columns.retained_sixth.map(x=>x.cut),sixBits);
  eq("all38-distinct",new Set([...deepBits,...coarseBits,...sixBits]).size,38);
  eq("no-new-coordinates",api.physical_columns.new_coordinates,0);
  eq("no-new-cuts",api.physical_columns.new_cuts,0);
  add("no-cut-allocation",!ar.includes("Fin 2 := ⟨")&&!ar.includes("highCarryAt_le_one")&&!ar.includes("caps_edge_ports"));
  add("no-new-forward-transport",!ar.includes("caps_forward_prefix")&&!ar.includes("profile_transport"));
  add("no-width8-binder",!/\b(hw8|width_eight)\b/.test(ar)&&!ar.includes("8≤width"));
  add("profile-preserves-prior",own("profile_columns").full_declaration.includes("exact { prior := old, gates := gates, selected := selected }"));
  add("original-preserves-prior",own("profile_original").full_declaration.includes("prior := old, refined_columns := columns"));
  add("original-same-existing-tuple",own("profile_original").full_declaration.includes("old.sixth_columns six seven eight height75 nine"));
  eq("retained105",api.original_caller.ordered_witnesses,parent.original_caller.ordered_witnesses);
  eq("retained105count",api.original_caller.ordered_witnesses.length,105);
  eq("old-guards",api.original_caller.conditional_guards,parent.original_caller.conditional_guards);
  eq("old-caller-hypotheses",api.original_caller.unchanged_hypotheses,parent.original_caller.unchanged_hypotheses);
  eq("no-public-premises",api.original_caller.new_public_width_or_carry_premises,[]);
  eq("no-new-existential-cuts",api.original_caller.new_conditional_cut_witnesses,[]);
  eq("no-new-existential-coordinates",api.original_caller.new_conditional_coordinate_witnesses,[]);
  const pub=own("caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_seventh_refined_values");
  add("same-early19",pub.full_declaration.includes("profile"+".prior".repeat(19)+".fifth"));
  add("same-prior-fifth-exclusion",pub.full_declaration.includes("profile.prior.prior.prior.prior.fifth_four_excluded"));
  add("same-prior-seven-two",pub.full_declaration.includes("profile.prior.prior.prior.seven_two_excluded"));
  add("same-prior-fourpairs",pub.full_declaration.includes("profile.prior.prior.four_pairs"));
  add("same-prior-sixth",pub.full_declaration.includes("profile.prior.sixth_values"));
  add("qualified-sixth-result",pub.full_type.includes("Terminal5TenEightSixthValues.SixthValues"));
  add("prior-result-prefix",pub.full_type.includes("Terminal5TenEightColumns.ThirdEightValues"));
  eq("previous-lists",api.results.previous_allowed,pure.derivation.previous_allowed);
  eq("new-lists",api.results.allowed,pure.derivation.allowed);
  eq("new29",api.results.allowed.reduce((s,x)=>s+x.length,0),29);
  eq("previous48",api.results.previous_allowed.reduce((s,x)=>s+x.length,0),48);
  eq("remaining19",api.results.additional_exclusions,19);
  const pv=own("profile_values").full_declaration;
  for(const n of ["six_one","six_six","seven_one","seven_five"])add("correlated-wrapper:"+n,pv.includes(n+"_refined_values y z A B C D E F G J K L M N O P R S previous g5 g9 g13 g17"));
  eq("audit-total",api.subjects.reduce((s,x)=>s+x.audits.length,0),19);
  for(const [name,value]of Object.entries(api.execution))eq("execution-false:"+name,value,false);
  return {schema:"P196_SEVENTH_REFINED_PAIR_STATIC_CHECKS_V1",scope:"Static source, complete type/body identity, import graph and SAME-witness interfaces only; no Lean or numerical certificate evaluation.",checks,check_count:checks.length,findings:checks.filter(c=>!c.ok),finding_count:checks.filter(c=>!c.ok).length};
}
