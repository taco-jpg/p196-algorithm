function buildPhase19Packet(H, extract, input) {
  const checks = [];
  const check = (name, pass, detail) => { checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}); if(!pass) throw Error(name); };
  const source = input.source;
  const declarations = extract(source.text);
  check("source_full_identity", JSON.stringify(H.pin(source.text))===JSON.stringify(source.pin));
  check("four_complete_declarations",declarations.length===4);
  check("three_axiom_commands",(source.text.match(/^#print axioms /gm)||[]).length===3);
  check("no_placeholder_or_native_decide",!(/\bsorry\b|\badmit\b|native_decide/.test(source.text)));
  check("explicit_joint_namespace",source.text.includes("open ExceptionalPrefix PrefixWindow45 JointChargeSupport"));
  check("only_two_original_imports",JSON.stringify(source.text.split("\n").filter(l=>l.startsWith("import ")))===JSON.stringify([
    "import P196.W20ScalarT240.Terminal20TwelveForwardPrefix",
    "import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport"]));
  const api = [];
  for(const spec of input.apiSpecs) {
    const r=input.sources[spec.key];
    check("full_source_"+spec.module,JSON.stringify(H.pin(r.text))===JSON.stringify(r.pin));
    const ds=extract(r.text);
    for(const name of spec.names){
      const d=ds.find(x=>x.name===name);
      check("complete_api_"+spec.module+"."+name,!!d);
      let type=d.type,body=d.body;
      if(spec.key==="spec" && name==="norm"){
        const at=d.full.indexOf("\n  | ");
        check("norm_equation_boundary",at>0);
        type=d.full.slice(0,at); body=d.full.slice(at+1);
      }
      const rec={module:spec.module,source:r.pin,name,kind:d.kind,full:d.full,type,body,
        full_pin:H.pin(d.full),type_pin:H.pin(type),body_pin:body===null?null:H.pin(body)};
      check("api_exact_full_"+spec.module+"."+name,r.text.includes(rec.full));
      api.push(rec);
    }
  }
  const oldType=extract(input.sources.tenth.text).find(d=>d.name==="caps_phase20_three_three_low_next_ninth_twelve").type;
  const newType=declarations.find(d=>d.name==="caps_phase20_low_twelve_phase19_tail").type;
  const binder = t => t.slice(t.indexOf("    (width :"),t.indexOf(" :\n    let Q"));
  check("original_fourteen_binders_preserved_except_width",binder(newType).replace("(hw13 : 13≤width)","(hw11 : 11≤width)")===binder(oldType));
  check("no_later_phase_premise",!(/h27|h36/.test(newType)));
  check("no_new_trajectory_evaluation",!source.text.includes("decide +kernel"));
  check("full_stationary_actual_edge",source.text.includes("19 (by decide) 13 (by decide) hw13"));
  check("actual_higher_carry_depth13",source.text.includes("let c := highCarry (b+19) Q 13"));
  for(const j of [10,11,12])check("actual_high_carry_step_"+j,source.text.includes("high_carry_step (b+19) Q "+j+" (by omega)"));
  for(const j of [10,11,12])check("actual_output_coordinate_"+j,source.text.includes("List.getElem?_take_of_lt (by decide : "+j+"<13)"));
  check("two_original_E_cases_kept",newType.includes("E=6 ∧ c 20 9=0 ∧ a 19 9=12 ∧ c 19 10=1")&&newType.includes("E=15 ∧ c 20 9=1 ∧ a 19 9=17 ∧ c 19 10=0"));
  check("phase18_case_correlation_kept",newType.includes("a 18 9=5 ∧ c 18 9=0")&&newType.includes("a 18 9=14 ∧ c 18 9=1")&&newType.includes("a 18 9=9 ∧ c 18 9=1 ∧ c 18 10=1 ∧ lowCarry (b+18) (Q 18) 10=0"));
  check("original_h19_ninth_kept",newType.includes("c 19 9=1"));
  check("original_target_three_cells",newType.includes("[12,15,9,3,3,14,2,16,15,E,X,Y,Z]"));
  const prior=input.priorGraph;
  const all=[...prior.original_records,...prior.source_records], by=new Map(all.map(r=>[r.module,r]));
  const order=[],seen=new Set();
  function visit(m){
    if(["Std","Lean.Elab.ElabRules"].includes(m)||seen.has(m))return;
    const r=by.get(m);check("import_record_"+m,!!r);
    for(const d of r.imports)visit(d);
    seen.add(m);order.push(m);
  }
  const imports=["P196.W20ScalarT240.Terminal20TwelveForwardPrefix","P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport"];
  imports.forEach(visit);
  const records=order.map(m=>by.get(m));
  check("only_retained_original_dependencies",records.every(r=>r.kind==="retained_original"));
  check("ninth_supplier_in_actual_closure",seen.has("P196.W20ScalarT240.Terminal20ThreeThreeLowNinthProfile"));
  check("tenth_supplier_in_actual_closure",seen.has("P196.W20ScalarT240.Terminal20ThreeThreeLowTwelveTenth"));
  for(const r of records)check("original_record_verbatim_"+r.module,JSON.stringify(r)===JSON.stringify(by.get(r.module)));
  const graph={
    schema:"p196-phase19-three-column-source-import-closure-v1",
    status:"SOURCE_METADATA_ONLY_NOT_EXECUTION_PLAN",
    root:"P196.W20ScalarT240.Terminal19IncomingThreeColumnActual",
    counts:{nodes:records.length+1,retained_original_records:records.length,new_sources:1},
    toolchain_imports:["Std","Lean.Elab.ElabRules"],
    topological_order:[...order,"P196.W20ScalarT240.Terminal19IncomingThreeColumnActual"],
    original_records:records,
    source_records:[{module:"P196.W20ScalarT240.Terminal19IncomingThreeColumnActual",imports,source:source.pin,status:"NOT_INVOKED",kind:"source_only"}],
    inherited_graph:input.priorGraphPin,
    qualification:"All inherited original records and their qualification fields are copied without adoption, decoder or execution. Historical source comments are not new execution claims."
  };
  return {api:{schema:"p196-phase19-three-column-called-api-v1",source:source.pin,records:api},declarations:{schema:"p196-phase19-three-column-complete-declarations-v1",source:source.pin,records:declarations},graph,checks:{schema:"p196-phase19-three-column-author-checks-v1",status:"STATIC_SOURCE_API_AND_METADATA_ONLY",source:source.pin,count:checks.length,checks,subject_invocations:0,model_invocations:0}};
}