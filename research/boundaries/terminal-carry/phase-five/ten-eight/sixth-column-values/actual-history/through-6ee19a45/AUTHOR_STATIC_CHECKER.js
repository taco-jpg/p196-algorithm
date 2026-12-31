function checkSixthPair(api, inverse, parent, pure, registry, selection, H, parse) {
  const checks=[];
  const add=(id,ok,detail)=>checks.push({id,ok:!!ok,...(ok||detail===undefined?{}:{detail})});
  const eq=(id,a,b)=>add(id,H.equal(a,b),{actual:a,expected:b});
  const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const byModule=new Map(api.whole_sources.map(s=>[s.module,s]));
  const all=[...api.own_declarations,...api.retained_defining_contracts];
  const key=d=>d.module+"|"+d.name;
  const catalogue=new Map(all.map(d=>[key(d),d]));
  const nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
  eq("source-count",api.subjects.length,2);
  eq("own-declaration-count",api.own_declarations.length,63);
  eq("retained-count",api.retained_defining_contracts.length,1358);
  eq("whole-count",api.whole_sources.length,99);
  eq("unique-catalogue",catalogue.size,all.length);
  for(const s of api.whole_sources){
    eq("whole-pin:"+s.module,H.textPin(s.full_source),pin(s.source));
    const parsed=parse(s.full_source,s.module,s.source,H);
    eq("whole-imports:"+s.module,parsed.imports,s.imports);
    eq("whole-boundary-pin:"+s.module,pin(nodes.get(s.module).source),pin(s.source));
  }
  for(const d of all){
    const s=byModule.get(d.module);
    add("decl-whole:"+key(d),!!s);
    eq("decl-source:"+key(d),pin(d.source),pin(s.source));
    eq("decl-content:"+key(d),H.textPin(d.full_declaration),pin(d.declaration_identity));
    add("decl-full-body:"+key(d),s.full_source.includes(d.full_declaration));
    add("decl-full-type:"+key(d),d.full_declaration.startsWith(d.full_type));
    if(Number.isInteger(d.source_start_utf16))eq("decl-offset:"+key(d),s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length),d.full_declaration);
  }
  for(const d of [...parent.own_declarations,...parent.retained_defining_contracts]){
    const current=catalogue.get(key(d));
    eq("retained-exact:"+key(d),current,d);
  }
  for(const d of pure.own_declarations)eq("own-pure-exact:"+key(d),catalogue.get(key(d)),d);
  for(const s of parent.whole_sources)eq("parent-whole-exact:"+s.module,byModule.get(s.module),s);
  for(const s of api.subjects){
    eq("subject-whole:"+s.module,s.full_source,byModule.get(s.module).full_source);
    eq("subject-pin:"+s.module,H.textPin(s.full_source),pin(s.source));
    const parsed=parse(s.full_source,s.module,s.source,H);
    eq("subject-imports:"+s.module,parsed.imports,s.imports);
    eq("subject-options:"+s.module,parsed.options,s.options);
    eq("subject-audits:"+s.module,parsed.audits.map(a=>a.command),s.ordered_audits);
    eq("subject-printed-labels:"+s.module,parsed.audits.map(a=>a.qualified_name),s.expected_printed_names);
    for(const audit of s.audits){
      const d=catalogue.get(s.module+"|"+audit.name);
      add("audit-defined:"+audit.qualified_name,!!d);
      add("audit-public:"+audit.qualified_name,d.visibility==="public");
      eq("audit-qualified:"+audit.qualified_name,audit.expected_output_name,d.qualified_name);
    }
    add("no-admit:"+s.module,!/\b(sorry|admit|native_decide)\b/.test(s.full_source));
    for(const d of parsed.declarations)eq("own-named-exact:"+key(d),catalogue.get(key(d)),d);
  }
  eq("audits-total",api.subjects.reduce((n,s)=>n+s.audits.length,0),20);
  const expectedEdges=api.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
  eq("all-edges",api.current_boundary.edges,expectedEdges);
  eq("modules",nodes.size,601);
  eq("project-edges",expectedEdges.filter(e=>e.kind==="project").length,1258);
  eq("sdk-edges",expectedEdges.filter(e=>e.kind==="sdk").length,31);
  eq("sdk-names",[...new Set(expectedEdges.filter(e=>e.kind==="sdk").map(e=>e.to))].sort(),["Lean","Std"]);
  const positions=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
  eq("topological-total",positions.size,601);
  for(const e of expectedEdges){
    if(e.kind==="project")add("edge-order:"+e.from+"->"+e.to,nodes.has(e.to)&&positions.get(e.to)<positions.get(e.from));
  }
  eq("missing",api.current_boundary.missing,[]);
  eq("cycles",api.current_boundary.cycles,[]);
  eq("unreachable",api.current_boundary.unreachable,[]);
  const accepted=new Map(registry.map(x=>[x.module,x])),selected=new Map(selection.subjects.map(x=>[x.module,x]));
  for(const n of api.current_boundary.nodes){
    if(n.status==="ACCEPTED1084_RESTORE_ONLY"){
      add("accepted-present:"+n.module,accepted.has(n.module));
      eq("accepted-source:"+n.module,pin(n.source),pin(accepted.get(n.module).source));
      eq("accepted-imports:"+n.module,n.imports,accepted.get(n.module).imports);
      eq("accepted-object-bytes:"+n.module,n.accepted_object.bytes,accepted.get(n.module).object.bytes);
      eq("accepted-object-sha256:"+n.module,n.accepted_object.sha256,accepted.get(n.module).object.sha256);
    }else if(n.status==="SELECTED_NATIVE66_NO_PER_SOURCE_OUTCOME_OR_ADOPTION_ASSERTED"){
      add("selected-present:"+n.module,selected.has(n.module));
      eq("selected-source:"+n.module,pin(n.source),pin(selected.get(n.module).source));
      eq("selected-imports:"+n.module,n.imports,selected.get(n.module).imports);
    }
  }
  const counted={};for(const n of nodes.values())counted[n.status]=(counted[n.status]||0)+1;
  eq("status-counts",counted,api.counts.status_counts);
  for(const d of api.direct_defining_contracts)eq("direct-exact:"+key(d),catalogue.get(key(d)),d);
  for(const binding of api.direct_private_helper_bindings){
    const current=api.subjects.find(s=>s.module===binding.use_module);
    eq("private-use-source",pin(binding.use_source),pin(current.source));
    add("private-alias-call",current.full_source.includes(binding.alias));
    eq("private-local",catalogue.get(key(binding.local_declaration)),binding.local_declaration);
    eq("private-target",catalogue.get(key(binding.target_declaration)),binding.target_declaration);
    add("private-binding-body",byModule.get(binding.binding_module).full_source.includes(typeof binding.full_binding==="string"?binding.full_binding:binding.full_binding.full_declaration));
    for(const route of [binding.import_route,binding.target_import_route]){
      eq("private-route-start:"+route.at(-1),route[0],current.module);
      for(let i=0;i+1<route.length;i++)add("private-route-edge:"+route[i]+"->"+route[i+1],nodes.get(route[i]).imports.includes(route[i+1]));
    }
  }
  for(const binding of api.public_alias_bindings){
    eq("public-alias-local",catalogue.get(key(binding.local_declaration)),binding.local_declaration);
    eq("public-alias-target",catalogue.get(key(binding.target_declaration)),binding.target_declaration);
    for(let i=0;i+1<binding.import_route.length;i++)add("public-route-edge:"+i,nodes.get(binding.import_route[i]).imports.includes(binding.import_route[i+1]));
  }
  const actual=api.subjects.find(s=>s.module.endsWith("SixthValuesActual"));
  const get=name=>catalogue.get(actual.module+"|"+name);
  const tr=get("TransportProfile").full_declaration,transport=get("profile_transport").full_declaration;
  for(let p=5;p<=20;p++){
    const depth=p<=8?6:p<=12?5:p<=16?4:3;
    const out=depth-(p%4===0?1:0);
    add("physical-cut:"+p,tr.includes("cut"+p+" : L"+p+".val=H rows base "+p+" "+depth));
    add("actual-forward:"+p,transport.includes("width rows hc base hb "+p+" "+depth+" "+out+" (by decide) (by decide) hw"+depth+" (by decide)"));
    add("retained-forward:"+p,tr.includes("forward"+p+" : (Q rows base "+(p+1)+").take "+out));
    add("retained-row:"+(p+1),tr.includes("q"+(p+1)+" : (Q rows base "+(p+1)+").take "+out));
    add("length-chain:"+p,transport.includes("congrArg (fun n : Nat => n-advance "+p+") len"+p));
    add("cut-constructor:"+p,transport.includes("cut"+p+" := cut"+p));
    add("forward-constructor:"+p,transport.includes("forward"+p+" := out"+p));
    add("row-constructor:"+(p+1),transport.includes("q"+(p+1)+" := q"+(p+1)));
  }
  const gates=get("profile_gates").full_declaration;
  for(const token of ["Terminal11SixFourth.caps_phase11_six_fourth_bound","Terminal17Backward.caps_phase19_common_future","Terminal21RigidFuture.caps_phase21_to24_rigid","Terminal5TenEightSevenTwo.caps_late_head_prefixes","take_value _ _ 5 3 (by decide) tr.q11","rw [←value11]","currentw.symm.trans oldw"])add("gate-join:"+token,gates.includes(token));
  const columns=get("profile_columns").full_declaration;
  for(const token of ["old.width_seven","old.deep.source","row5 w x.val y.val","prior := old","common_future := common","tr.cut19.trans high19","tr.cut20.trans high20"])add("column-join:"+token,columns.includes(token));
  eq("no-new-public-width",api.original_caller.new_public_width_or_carry_premises,[]);
  eq("same105-witness-order",api.original_caller.ordered_witnesses,parent.original_caller.ordered_witnesses);
  eq("same105-count",api.original_caller.ordered_witnesses.length,105);
  eq("same-caller-hypotheses",api.original_caller.unchanged_hypotheses,parent.original_caller.unchanged_hypotheses);
  eq("same-guards",api.original_caller.conditional_guards,parent.original_caller.conditional_guards);
  const oldArgs="width rows base "+api.original_caller.ordered_witnesses.join(" ");
  add("typed-prior105",get("OriginalProfile").full_declaration.includes("prior : Terminal5TenEightFourPairs.OriginalProfile "+oldArgs));
  const orig=get("profile_original").full_declaration;
  add("same-parent-witnesses",orig.includes(":= old.four_pair_columns six seven eight height75 nine"));
  add("wrapped-allowance",orig.includes("(nextBase_allowed base hb)"));
  add("typed-prior-constructor",orig.includes("prior := old, sixth_columns := columns"));
  add("same-coordinate-rewrites",orig.includes("rw [←current.prior.wvalue,←current.prior.xvalue,←current.prior.deep.yvalue]"));
  const publicResult=get("caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_sixth_values").full_declaration;
  add("same-early-depth18",publicResult.includes("profile"+".prior".repeat(18)+".fifth"));
  add("retained-fifth4",publicResult.includes("fifth_four_excluded six seven eight height75 nine"));
  add("retained-seven2",publicResult.includes("seven_two_excluded six seven eight height75 nine"));
  add("retained-fourpairs",publicResult.includes("profile.prior.four_pairs six seven eight height75 nine"));
  const counts=api.results.four_correlated_covers.map(r=>r[2].length);
  eq("cover-lengths",counts,[13,8,13,14]);
  eq("cover-total",counts.reduce((a,b)=>a+b,0),48);
  eq("no-per-value-existence",api.results.existence_of_each_retained_value_asserted,false);
  eq("inverse-current",pin(inverse.current),pin(actual.source));
  eq("new-file-addition",inverse.addition.after,actual.full_source);
  eq("new-file-before",inverse.addition.before,null);
  eq("partial-pin",H.textPin(inverse.saved_partial.full_source),pin(inverse.saved_partial.source));
  let forward=inverse.saved_partial.full_source;
  for(let i=0;i<inverse.development.operations.length;i++){
    const op=inverse.development.operations[i];
    eq("inverse-forward-span:"+i,forward.slice(op.offset_utf16,op.offset_utf16+op.before.length),op.before);
    forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);
  }
  eq("inverse-forward-whole",forward,actual.full_source);
  let reverse=actual.full_source;
  for(let i=inverse.development.operations.length-1;i>=0;i--){
    const op=inverse.development.operations[i];
    eq("inverse-reverse-span:"+i,reverse.slice(op.offset_utf16,op.offset_utf16+op.after.length),op.after);
    reverse=reverse.slice(0,op.offset_utf16)+op.before+reverse.slice(op.offset_utf16+op.after.length);
  }
  eq("inverse-reverse-whole",reverse,inverse.saved_partial.full_source);
  eq("no-existing-source-mutation",inverse.existing_sources_modified,0);
  for(const [k,v]of Object.entries(api.execution))eq("execution-zero:"+k,v,0);
  return {schema:"P196_SIXTH_VALUES_AUTHOR_STATIC_CHECKS_V1",status:"STATIC_ONLY",count:checks.length,failures:checks.filter(c=>!c.ok),checks,lean_invocations:0,source_invocations:0,provider_invocations:0,certificate_evaluations:0,numeric_search:0};
}
