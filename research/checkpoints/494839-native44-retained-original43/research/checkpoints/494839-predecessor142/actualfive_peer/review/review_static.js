function reviewFiveCarryActual(input,H) {
  const checks=[];
  function ck(id,pass,detail={}){checks.push({id,pass:!!pass,...detail});}
  function eqPin(a,b){return !!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
  function compact(s){return s.replace(/\s+/g," ").trim();}
  function extract(source){
    const marks=[...source.matchAll(/^(?:(private|protected)\s+)?(theorem|def|structure|inductive|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
    return marks.map((m,i)=>{
      let full=source.slice(m.index,i+1<marks.length?marks[i+1].index:source.length);
      const cut=full.search(/\n(?=#print axioms|end [A-Za-z]|\/--|\/-!)/);
      if(cut>=0)full=full.slice(0,cut);
      full=full.trimEnd();
      const sep=m[2]==="theorem"?full.indexOf(" := by"):full.indexOf(" :=");
      const type=sep>=0?full.slice(0,sep).trimEnd():full;
      const body=sep>=0?full.slice(sep+4).trim():null;
      return {name:m[3],kind:m[2],visibility:m[1]||"public",full,type,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:body===null?null:H.pin(body)};
    });
  }
  function binders(type){
    const p=type.indexOf("(");let i=p;const out=[];
    while(i>=0&&i<type.length){
      while(/\s/.test(type[i]||"")&&i<type.length)i++;
      if(type[i]!=="(")break;
      let d=0,j=i;
      for(;j<type.length;j++){if(type[j]==="(")d++;else if(type[j]===")"){d--;if(d===0){j++;break;}}}
      const full=type.slice(i,j);out.push({name:full.slice(1).match(/^[A-Za-z0-9_]+/)?.[0],full});i=j;
    }
    return out;
  }
  const src=input.source.text, assembly=input.assembly.value, finite=input.finiteAPI.value, index=input.index.value;
  for(const [key,record] of Object.entries(input.sources))ck("source_pin."+key,eqPin(H.pin(record.text),record.pin),{pin:record.pin});
  for(const [key,record] of Object.entries({source:input.source,assembly:input.assembly,finiteAPI:input.finiteAPI,index:input.index,priorAPI:input.priorAPI,pairReview:input.pairReview,pairAPI:input.pairAPI,old61:input.old61}))ck("record_pin."+key,eqPin(H.pin(record.text),record.pin),{pin:record.pin});
  ck("assembly.complete_source",["header","prefix","guards","steps","main"].map(k=>assembly.parts[k]).join("")===src,{parts:Object.keys(assembly.parts)});
  ck("assembly.source_descriptor",eqPin(assembly.source,input.source.pin));
  ck("assembly.finite_index",eqPin(assembly.finite_source_index,input.index.pin));
  ck("new_subject.no_unproved_bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
  ck("new_subject.namespace",src.includes("namespace W20ScalarT240.Terminal22FiveCarryCut"));
  ck("new_subject.explicit_carry_namespace",src.includes("open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport CarryTaggedPrefixTransport"));
  const declarations=extract(src);
  ck("new_subject.three_whole_declarations",declarations.length===3,{names:declarations.map(d=>d.name)});
  const generic=declarations.find(d=>d.name==="caps_phase22_five_carry_bad_seed_impossible");
  const original=declarations.find(d=>d.name==="caps_phase20_low_twelve_thirteen_five_quadruples_excluded");
  ck("new_subject.two_public_endpoints",declarations.filter(d=>d.visibility==="public").length===2);
  const printNames=[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  ck("new_subject.two_exact_prints",JSON.stringify(printNames)===JSON.stringify([generic.name,original.name]),{printNames});
  const old61=extract(input.old61.text).find(d=>d.name==="caps_phase20_low_twelve_thirteen_sixty_one_parameters");
  const nowBinders=binders(original.type),oldBinders=binders(old61.type);
  ck("original.fifteen_binders",nowBinders.length===15&&oldBinders.length===15,{names:nowBinders.map(x=>x.name)});
  for(let i=0;i<Math.max(nowBinders.length,oldBinders.length);i++)ck("original.binder."+i,nowBinders[i]?.full===oldBinders[i]?.full,{name:nowBinders[i]?.name,current:nowBinders[i]?.full,prior:oldBinders[i]?.full});
  ck("original.no_extra_h27",!nowBinders.some(x=>x.name==="h27"));
  ck("original.width12_explicit",nowBinders.find(x=>x.name==="hw12")?.full==="(hw12 : 12≤width)");
  ck("original.same_actual_quadruple",original.type.endsWith("((rows.getD (b+21) []).getD 9 0,\n      highCarry (b+21) (rows.getD (b+21) []) 10,\n      (rows.getD (b+22) []).getD 10 0,\n      (rows.getD (b+22) []).getD 11 0)∉badParameters"));
  ck("generic.only_required_inputs",JSON.stringify(binders(generic.type).map(x=>x.name))===JSON.stringify(["width","rows","hc","b","hb","hw12","h22","h27","h36"]));
  const directImports=[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  const expectedImports=Array.from({length:23},(_,i)=>"P196.W20ScalarT240.Terminal22FiveCarryCutStep"+(i+22)).concat([
    "P196.W20ScalarT240.Terminal22ThirteenPrefixScaffold","P196.W20ScalarT240.Terminal20TwelvePhase27Guard","P196.W20ScalarT240.Terminal45GlobalDomain"]);
  ck("imports.exact26",JSON.stringify(directImports)===JSON.stringify(expectedImports),{directImports});
  const indexMap=new Map(index.files.map(x=>[x.module,x]));
  const finiteMap=new Map(finite.declarations.map(x=>[x.name,x]));
  ck("finite_API.exact_index",eqPin(finite.source_index,input.index.pin));
  ck("finite_API.unique123",finite.declarations.length===123&&finiteMap.size===123);
  ck("finite_API.theorems25",finite.declarations.filter(x=>x.kind==="theorem").length===25);
  const finiteRecords=[];
  for(const d of finite.declarations){
    const row=indexMap.get(d.module);
    ck("finite_API."+d.name+".source_pin",eqPin(row,d.source),{module:d.module,source:d.source});
    ck("finite_API."+d.name+".full_type_pin",eqPin(H.pin(d.type),d.type_pin));
    ck("finite_API."+d.name+".not_invoked",d.source_status==="NOT_INVOKED");
    if(typeof d.full==="string"){
      ck("finite_API."+d.name+".full_decl_pin",eqPin(H.pin(d.full),d.full_pin));
      const colon=d.full.indexOf(":=");
      ck("finite_API."+d.name+".body_pin",colon>=0&&eqPin(H.pin(d.full.slice(colon+2).trim()),d.body_pin));
      const sourceRecord=Object.values(input.sources).find(s=>s.pin.git_blob===d.source.git_blob);
      if(sourceRecord)ck("finite_API."+d.name+".source_occurrence",sourceRecord.text.includes(d.full));
    }
    finiteRecords.push(d);
  }
  const priorNames=["members","phase22Ten","caps_extend_actual_prefix","caps_original22_eleven","caps_phase20_low_twelve_phase27_prefix","headDomain","caps_head_domain","headDigit","HeadData","caps_head_data","getD_take_before","highCarry","advance"];
  const priorAPIs=input.priorAPI.value.complete_dependency_APIs.filter(d=>priorNames.includes(d.name));
  ck("prior_API.count13",priorAPIs.length===13);
  for(const d of priorAPIs){
    const rec=Object.values(input.sources).find(r=>r.pin.git_blob===d.source.git_blob);
    ck("prior_API."+d.name+".whole_source_pin",!!rec&&eqPin(rec.pin,d.source),{module:d.module,source:d.source});
    ck("prior_API."+d.name+".whole_decl_occurrence",!!rec&&rec.text.includes(d.full));
    ck("prior_API."+d.name+".whole_decl_pin",eqPin(H.pin(d.full),d.full_pin));
    ck("prior_API."+d.name+".whole_type_pin",eqPin(H.pin(d.type),d.type_pin));
    if(d.body!==null&&d.body!==undefined)ck("prior_API."+d.name+".whole_body_pin",eqPin(H.pin(d.body),d.body_pin));
  }
  const newPriorSpecs=[
    ["transport",["selectRows","selectTree","taggedStepClaim","caps_tagged_tree_forward_mem"],"P196.W20ScalarT240.CarryTaggedPrefixTransport"],
    ["global45",["globalDomain45","mem_globalDomain45_iff","caps_phase45_global_domain"],"P196.W20ScalarT240.Terminal45GlobalDomain"],
    ["oldguard",["restrictionGuard"],"P196.W20ScalarT240.Terminal22N12OneCoefficientRestrictionGuards"]
  ];
  const newPrior=[];
  for(const [key,names,module]of newPriorSpecs){
    const decls=extract(input.sources[key].text);
    for(const name of names){
      const d=decls.find(x=>x.name===name);ck("prior_API."+name+".present",!!d);
      if(d)newPrior.push({...d,module,source:input.sources[key].pin});
    }
  }
  const macro=input.priorAPI.value.retained_macro;
  ck("macro.exact_source",eqPin(macro.source,input.sources.macro.pin));
  ck("macro.complete_text",input.sources.macro.text.includes(macro.full)&&eqPin(H.pin(macro.full),macro.pin));
  ck("macro.exact_private_target",eqPin(macro.exact_private_target_source,input.sources.crop.pin));
  ck("crop.length_bound",src.includes("(retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj"));
  ck("crop.length_from_same_actual_cap",src.includes("(caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length"));
  ck("head.correct_OuterHead_origin",priorAPIs.filter(d=>["headDigit","HeadData","caps_head_data"].includes(d.name)).every(d=>d.module==="P196.W20ScalarT240.OuterHead"&&d.source.git_blob===input.sources.head.pin.git_blob));
  ck("head.actual_row_and_base",src.includes("caps_head_domain width rows hc (b+s) (base_phase_lt240 b s hb hs)"));
  ck("head.no_scalar_normalization",!/\bscalarCarry\b/.test(src));
  ck("guard.exact_retained_guard",finiteMap.get("targetGuard").full.includes("Terminal22N12OneCoefficientRestriction.restrictionGuard s q"));
  const steps=[];
  let k=12;
  for(let s=22;s<=44;s++){
    const target=s+1,drop=s%4===0?1:0,nextK=k-drop;
    const theorem=finiteMap.get("step"+s);
    const expectedType=`theorem step${s} :\n    taggedStepClaim ${s} pAt${s}_0 pAt${s}_1 pTree${target}_0 pTree${target}_1 (targetGuard ${target})`;
    ck("step."+s+".complete_type",theorem?.type===expectedType,{source_width:k,target_width:nextK});
    ck("step."+s+".source_import",directImports.includes(theorem?.module));
    const call=`have moved := caps_tagged_tree_forward_mem width rows hc b hb ${s} (by decide)\n      ${k} (by decide) hw${k} pAt${s}_0 pAt${s}_1 pTree${target}_0 pTree${target}_1\n      (targetGuard ${target}) reach${s} guard${target} step${s}`;
    ck("step."+s+".exact_application",src.includes(call),{call});
    const reach=`have reach${target} : (Q ${target}).take ${nextK}∈selectRows\n      (highCarry (b+${target}) (Q ${target}) ${nextK}) pAt${target}_0 pAt${target}_1 := by`;
    ck("step."+s+".same_target_actual_carry",src.includes(reach),{reach});
    const head=`have head${target} : headDigit ((Q ${target}).take ${nextK})∈headDomain ${target} :=\n    actualHead ${target} ${nextK} (by decide) (by decide) hw${nextK}\n      (by rcases hb with rfl | rfl | rfl <;> decide)`;
    ck("step."+s+".same_target_head",src.includes(head));
    const guard=`have guard${target} : targetGuard ${target} ((Q ${target}).take ${nextK})=true := by`;
    ck("step."+s+".same_target_guard",src.includes(guard));
    if(![27,36,45].includes(target)){
      const bool=`change (((decide (headDigit ((Q ${target}).take ${nextK})∈headDomain ${target}) && true) && true) && true)=true`;
      ck("step."+s+".parenthesized_boolean",src.includes(bool));
    }
    steps.push({source_phase:s,target_phase:target,source_width:k,target_width:nextK,advance:drop,source_family:["pAt"+s+"_0","pAt"+s+"_1"],target_family:["pTree"+target+"_0","pTree"+target+"_1"],source_inlet:`highCarry (b+${s}) (Q ${s}) ${k}`,target_inlet:`highCarry (b+${target}) (Q ${target}) ${nextK}`,finite_theorem:theorem?.name,finite_source:theorem?.source,complete_call:call});
    k=nextK;
  }
  ck("step.exact23_applications",(src.match(/have moved := caps_tagged_tree_forward_mem/g)||[]).length===23&&steps.length===23);
  ck("step.exact23_tree_rewrites",(src.match(/rw \[members_selectTree\] at moved/g)||[]).length===23);
  ck("step.final_width6",k===6);
  ck("guard27.prefix_projection",src.includes("have fixed : ((Q 27).take 11).take 7=[14,13,6,4,6,5,2] := by\n      simpa only [List.take_take] using h27"));
  ck("guard27.parenthesized_boolean",src.includes("change (((decide (headDigit ((Q 27).take 11)∈headDomain 27) && decide (((Q 27).take 11).take 7=[14,13,6,4,6,5,2])) && true) && true)=true"));
  ck("guard36.exact_actual_fifth",src.includes("(crop 36 9 4 (by decide) hw9 (by decide)).trans h36"));
  ck("guard36.parenthesized_boolean",src.includes("change (((decide (headDigit ((Q 36).take 9)∈headDomain 36) && true) && decide (((Q 36).take 9).getD 4 0=13)) && true)=true"));
  ck("guard45.original_global_theorem",src.includes("Terminal45GlobalDomain.caps_phase45_global_domain width rows hc b hb"));
  ck("guard45.complete_equivalence",src.includes("(Terminal45GlobalDomain.mem_globalDomain45_iff _).mp global"));
  ck("guard45.same_four_prefix",src.includes("have fixed : ((Q 45).take 6).take 4∈Terminal53.terminalDomain 45 ∧\n        ((Q 45).take 6).take 4≠[4,5,10,9]"));
  ck("guard45.parenthesized_boolean",src.includes("change (((decide (headDigit ((Q 45).take 6)∈headDomain 45) && true) && true) &&\n      (decide (((Q 45).take 6).take 4∈Terminal53.terminalDomain 45) &&\n       decide (((Q 45).take 6).take 4≠[4,5,10,9])))=true"));
  ck("seed22.both_actual_carry_branches",src.includes("simpa only [selectRows,pAt22_0,pAt22_1,ite_self] using h22")&&finiteMap.get("pAt22_0").full.endsWith(":= badSeeds")&&finiteMap.get("pAt22_1").full.endsWith(":= badSeeds"));
  for(const c of[0,1]){
    ck("final45.empty_tree."+c,compact(finiteMap.get("pTree45_"+c).full)===`def pTree45_${c} : PrefixTree := .empty`);
    ck("final45.members_alias."+c,compact(finiteMap.get("pAt45_"+c).full)===`def pAt45_${c} : List (List Nat) := members pTree45_${c}`);
  }
  ck("final45.contradiction_exact",src.includes("simpa only [selectRows,pAt45_0,pAt45_1,pTree45_0,pTree45_1,\n    members,ite_self,List.not_mem_nil] using reach45"));
  const expectedBad="[(10,0,13,11),(10,1,2,8),(10,1,2,9),(10,1,3,9),(14,1,4,2)]";
  ck("seed.exact_five_parameters",finiteMap.get("badParameters").full.endsWith(expectedBad),{literal:expectedBad});
  ck("original.actual_VKxy",src.includes("let V := (Q 21).getD 9 0\n  let K := highCarry (b+21) (Q 21) 10\n  let x := (Q 22).getD 10 0\n  let y := (Q 22).getD 11 0"));
  ck("original.exact_width11_supplier",src.includes("Terminal22ThirteenPrefixScaffold.caps_original22_eleven\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21"));
  ck("original.extend_same_actual22_at11",src.includes("Terminal22ThirteenPrefixScaffold.caps_extend_actual_prefix\n    width rows hc b hb 22 (by decide) 11 hw12"));
  ck("original.same_actual_y_extension",src.includes("have prefix12 : (Q 22).take 12=seed V K x y"));
  ck("original.seed_membership_from_actual_tuple",src.includes("rw [prefix12]\n    exact seed_mem V K x y bad"));
  ck("original.phase27_derived_non_circular",src.includes("(Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21).1"));
  ck("original.final_same_rows",src.includes("exact caps_phase22_five_carry_bad_seed_impossible\n    width rows hc b hb hw12 member prefix27 h36"));
  ck("scope.no_phase53_or_later_cut",!/\b(?:h49|h53|phase53|Phase53|actual31|remainingParameters)\b/.test(src));
  ck("scope.no_uncompiled_survivor_membership",!/\b(?:hparents|hpairs|survivor|Survivor|ninePairs)\b/.test(original.full));

  ck("dependencies.exact_finite_transport",eqPin(index.transport,input.sources.transport.pin));
  ck("dependencies.exact_finite_guard",eqPin(index.guards_reused,input.sources.oldguard.pin));
  ck("dependencies.pair_review_API",eqPin(input.pairReview.value.complete_API,input.pairAPI.pin));
  const pairedTransport=input.pairAPI.value.subjects.find(x=>x.module==="P196.W20ScalarT240.CarryTaggedPrefixTransport");
  ck("dependencies.paired_transport_source",eqPin(pairedTransport?.source,input.sources.transport.pin));
  ck("dependencies.paired_clock_source",input.pairReview.value.subjects.some(x=>x.module==="P196.W20ScalarT240.ClockOneBoundaryCompatibility"&&eqPin(x.source,index.clock_one)));
  for(const d of newPrior.filter(x=>x.module==="P196.W20ScalarT240.CarryTaggedPrefixTransport")){
    const prior=pairedTransport.declarations.find(x=>x.name===d.name);
    ck("dependencies.transport."+d.name+".whole_declaration",!!prior&&prior.full===d.full);
    ck("dependencies.transport."+d.name+".whole_type",!!prior&&prior.type===d.type);
  }
  const passed=checks.every(c=>c.pass);
  return {
    comparison:{schema:"p196-five-carry-actual-independent-source-comparison-v1",status:passed?"PASS_SOURCE_API_ONLY_NOT_INVOKED":"CHECKS_FAILED",subject:input.source.pin,assembly:input.assembly.pin,finite_source_index:input.index.pin,finite_public_API:input.finiteAPI.pin,prior_complete_API:input.priorAPI.pin,transport_complete_API:input.pairAPI.pin,transport_independent_peer:input.pairReview.pin,counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,subject_declarations:declarations.length,public_endpoints:2,axiom_prints:printNames.length,prior_complete_APIs:priorAPIs.length+newPrior.length,finite_public_records:finiteRecords.length,finite_complete_declarations:finiteRecords.filter(d=>typeof d.full==="string").length,actual_transports:steps.length},checks,actual_transports:steps,original_parameter_comparison:{baseline:input.old61.pin,current:input.source.pin,prior:oldBinders,current_binders:nowBinders,comparison:"exact bytes for every one of 15 parenthesized binders"},qualification:{source:"NOT_INVOKED",reviewer_Lean_invocations:0,reviewer_model_calls:0,reviewer_source_mutations:0,reviewer_original_intakes:0,finite_proof_and_data_review_owner:"/root/frontier_audit",finite_table_proof_review_repeated:false}},
    API:{schema:"p196-five-carry-actual-complete-API-v1",status:"SOURCE_ONLY_NOT_INVOKED",subject:{module:"P196.W20ScalarT240.Terminal22FiveCarryCut",source:input.source.pin},complete_subject_declarations:declarations,complete_prior_APIs:priorAPIs.concat(newPrior),retained_macro:macro,inherited_macro_import_paths:input.priorAPI.value.import_paths,finite_public_descriptor:input.finiteAPI.pin,complete_finite_public_contracts:finiteRecords,actual_imports:directImports,source_invocations:0,transition_model_invocations:0}
  };
}
