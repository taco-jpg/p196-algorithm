function verifySource237(files,H,U,S) {
  const out=[], add=(id,pass,evidence)=>{out.push({id,pass:!!pass,evidence});};
  const src=files["draft/OneEightLow111ThirteenCompleteSuccessor.lean"];
  const audit=files["draft/OneEightLow111ThirteenCompleteSuccessorAudit.lean"];
  const decls=U.decls(src), ads=U.decls(audit), by=Object.fromEntries(decls.map(d=>[d.name,d]));
  const pub=decls.filter(d=>d.kind==="theorem"&&!d.private);
  const name="same_small_low110_thirteen_complete_successor";
  add("one_public_endpoint",pub.length===1&&pub[0].name===name,pub.map(d=>d.name));
  add("one_full_literal",ads.filter(d=>d.kind==="theorem").length===1&&ads[0].name==="literal_"+name,ads.map(d=>d.name));
  const expectedImports=["OneEightLow111ThirteenSevenContraction","OneEightLow111ThirteenEightSuccessor","OneEightLow111FiveThirteenNineSuccessor"];
  add("exact_imports",JSON.stringify([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(expectedImports),expectedImports);
  add("literal_import",/^import OneEightLow111ThirteenCompleteSuccessor\n/.test(audit),"sole current target");
  add("source_balanced",U.balanced(src),"delimiters");
  add("audit_balanced",U.balanced(audit),"delimiters");
  for(const [label,raw] of [["source",src],["audit",audit]]){
    add(label+"_no_proof_holes",!/\b(?:sorry|admit|sorryAx)\b/.test(raw),"no proof-hole spelling");
    add(label+"_no_new_axiom_declarations",!/^(?:axiom|unsafe|opaque)\b/m.test(raw),"declarations");
    add(label+"_no_dynamic_compilation_commands",!/^#(?:eval|reduce|native_decide)\b/m.test(raw),"no execution command");
    add(label+"_autoimplicit_false",raw.includes("set_option autoImplicit false"),"source option");
    add(label+"_async_false",raw.includes("set_option Elab.async false"),"source option");
  }
  const queries=raw=>[...raw.matchAll(/^#(check|print axioms)\s+(\S+)\s*$/gm)].map(m=>({kind:m[1],name:m[2]}));
  add("source_queries",JSON.stringify(queries(src))===JSON.stringify([{kind:"check",name},{kind:"print axioms",name}]),queries(src));
  add("audit_queries",JSON.stringify(queries(audit))===JSON.stringify([{kind:"check",name:"literal_"+name},{kind:"print axioms",name:"literal_"+name}]),queries(audit));
  const ph=S.binders(pub[0].header), ah=S.binders(ads[0].header);
  const parent=U.decls(files["reference/SmallSurvivorSource.lean"]).find(d=>d.name==="same_small_low110_surviving_next_support");
  const parentHeader=S.binders(parent.header);
  add("exact_original17_inputs",JSON.stringify(ph.args)===JSON.stringify(parentHeader.args)&&JSON.stringify(ph.groups)===JSON.stringify(parentHeader.groups),ph.args);
  add("literal17_inputs",ph.args.length===17&&ah.args.length===17&&JSON.stringify(ph.args)===JSON.stringify(ah.args),ah.args);
  add("literal_full_application",U.compact(ads[0].body)===U.compact("by\n  exact "+name+" "+ph.args.join(" ")),ads[0].body.trim());
  add("whole_parent_first_conjunct",ph.result.startsWith("SmallLow110NextSupport P U W L i ∧"),ph.result);
  add("q13_is_conclusion_guard",ph.result.includes("L i=13 →")&&!ph.groups.some(g=>g.type.includes("=13")),"no new caller Q13 premise");
  add("single_same_original_index",ph.result.includes("Q13CompleteSuccessorSupport P U W L i"),"same P/U/W/L/i");
  const aliases=Object.keys(S.templates);
  for(const alias of aliases)add("literal_expands_"+alias,!new RegExp("\\b"+alias+"\\b").test(audit),"fully expanded literal");
  const definitionOrigins=JSON.parse(files["LITERAL_DEFINITION_ORIGINS.json"]);
  const defs=U.decls(files["LITERAL_DEFINITIONS.lean.txt"]);
  const originSource={...files,"draft/OneEightLow111ThirteenCompleteSuccessor.lean":src};
  for(const d of defs){
    const o=definitionOrigins.find(x=>x.name===d.name);
    const exact=!!o&&o.paths.some(path=>U.decls(originSource[path]||"").some(x=>x.name===d.name&&x.block===d.block));
    add("actual_definition_"+d.name,exact,o&&o.paths);
  }
  const supplierArgs="P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state";
  for(const [supplier,path] of [
    ["same_small_low110_thirteen_seven_contraction","reference/ThirteenSevenContraction.lean"],
    ["same_small_low110_thirteen_eight_successor","reference/ThirteenEightSuccessor.lean"],
    ["same_small_low110_five_thirteen_nine_successor","reference/FiveThirteenNineSuccessor.lean"]]){
    const sd=U.decls(files[path]).find(d=>d.name===supplier), sh=sd&&S.binders(sd.header);
    add("supplier_input_"+supplier,!!sh&&JSON.stringify(sh.args)===JSON.stringify(ph.args)&&JSON.stringify(sh.groups)===JSON.stringify(ph.groups),path);
    add("supplier_application_"+supplier,U.compact(pub[0].body).includes(U.compact(supplier+" "+supplierArgs)),supplierArgs);
  }
  const copied=U.decls(files["reference/ThirteenEightSuccessor.lean"]).find(d=>d.name==="survivor_thirteen_base");
  add("one_exact_reused_helper_zero_credit",by.survivor_thirteen_base.block===copied.block,H.fingerprint(copied.block));
  add("no_new_row_primitive",!/\b(?:row_ng|row_high|row_low|row_grow|folded_emission|carry_bounded|admissible_next)\b/.test(src),"existing full suppliers only");
  add("no_large_context_omega",decls.filter(d=>d.kind==="theorem"&&/\bomega\b/.test(d.body)).every(d=>!/\(P U\s*:/.test(d.header)),"omega restricted to Nat scalar hypotheses");
  add("public_no_omega",!/\bomega\b/.test(pub[0].body),"exact supplier/projection/equality composition");
  add("public_no_choose",!/\b(?:Classical|Exists\.choose|choose)\b/.test(pub[0].body),"same supplied witnesses");
  add("actual_retained_parent",pub[0].body.includes("have previous := sevenResult.1")&&pub[0].body.includes("refine ⟨previous,?_⟩"),"entire original228 parent");
  add("original_base_derived",pub[0].body.includes("survivor_thirteen_base base survivor13"),"base2 derived internally");
  add("successor_cases_derived",pub[0].body.includes("thirteen_next_u_cases (U j) returnedBase lower upper sumValue"),"U7/U8/U9 from SAME q13 return");
  add("seven_guarded_supplier",pub[0].body.includes("sevenResult.2 qThirteen seven"),"Q13 + actual U7");
  add("eight_guarded_supplier",pub[0].body.includes("eightResult.2 qThirteen eight"),"Q13 + actual U8");
  add("nine_guarded_supplier",pub[0].body.includes("nineResult.2.2 qThirteen nine"),"Q13 alternative, base7");
  add("full_branch_support_retained",U.compact(by.Q13ExistingBranchSupport.body)===U.compact("(U i=7 ∧ FiveSevenContractionSupport P U W L i) ∨ (U i=8 ∧ SixEightSuccessorSupport P U W L i) ∨ (U i=9 ∧ SevenEightNineSuccessorSupport P U W L i 7)"),"all three complete support predicates");
  add("exact_following_bands",U.compact(by.Q13FollowingValue.body)===U.compact("q≤5 ∨ (9≤q ∧ q≤13) ∨ (q=17 ∨ q=18)"),"disjoint 0..5/9..13/17..18");
  add("q_decoder_same_u",by.Q13BranchConsequences.body.includes("U i=7+Q i/8"),"same physical U");
  add("q_decoder_same_matched",by.Q13BranchConsequences.body.includes("Matched P W i (5+Q i/8)"),"same P/W/i");
  add("next_room_retained",by.Q13BranchConsequences.body.includes("j<W ∧ SmallLow011SelectedRows U L j"),"room and actual next row");
  add("q0_exact_lower",by.Q13CompleteSuccessorSupport.body.includes("(Q j=0 → LowerMismatch P W k ∧ U k=4)"),"same k=j+1");
  add("q17_exact_endpoints",U.compact(by.Q13CompleteSuccessorSupport.body).includes(U.compact("(Q j=17 → (Matched P W k 0 ∧ U k=7) ∨ (LowerMismatch P W k ∧ U k=6))")),"same k=j+1");
  add("complete_original_entry",by.Q13CompleteSuccessorSupport.body.includes("SmallLow110SurvivingAt P U W L i 2"),"original SAME entry");
  add("all_reflected_bits_retained",["FiveSevenContractionSupport","SixEightSuccessorSupport","SevenEightNineSuccessorSupport"].every(x=>by.Q13ExistingBranchSupport.body.includes(x)),"full parents preserve actual free a/b/c");
  add("zero_endpoint_uses_classification",by.zero_existing_endpoint.body.includes("selected_matched_not_zero")&&by.zero_existing_endpoint.body.includes("zero_lower_value")&&by.zero_existing_endpoint.body.includes("zero_or_seventeen_not_upper"),"all three phase alternatives handled");
  add("seventeen_endpoint_uses_classification",by.seventeen_existing_endpoint.body.includes("selected_matched_seventeen")&&by.seventeen_existing_endpoint.body.includes("seventeen_lower_value")&&by.seventeen_existing_endpoint.body.includes("zero_or_seventeen_not_upper"),"all three phase alternatives handled");
  add("no_import_of_r0_only_232",!expectedImports.includes("OneEightLow111SmallSevenLowerFour"),"Q13/U7 uses R1 source236");
  const old=files["history/INITIAL_SOURCE_DRAFT.lean.txt"], delta=JSON.parse(files["history/COMMENT_STATUS_DELTA.json"]);
  add("comment_only_whole_inverse",old.replace(delta.before,delta.after)===src&&src.replace(delta.after,delta.before)===old,"one status-comment line");
  add("all_declarations_exact_after_comment",JSON.stringify(U.decls(old))===JSON.stringify(decls),"proofs and complete statements unchanged");
  const fullComparison=S.compare(ph.result,ah.result);
  const expandedInputs=ph.groups.map((g,i)=>({names:g.names,...S.compare(g.type,ah.groups[i].type)}));
  add("expanded_full_result",fullComparison.pass,{source_expansions:fullComparison.source_expansions,literal_expansions:fullComparison.literal_expansions});
  expandedInputs.forEach((r,i)=>add("expanded_input_"+i,r.pass,r.names));
  const restoredGenerator=files["tools/GENERATE_AUDIT.js"].replaceAll("generate237Audit","generate236Audit").replaceAll("OneEightLow111ThirteenCompleteSuccessor","OneEightLow111ThirteenSevenContraction");
  add("audit_generator_exact_delta",restoredGenerator===files["reference/GENERATE236_AUDIT.js"],"only target/module identifiers adapted");
  return {schema:"p196-source237-author-data-v1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_DATA",checks:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,observations:out,expanded:{inputs:expandedInputs,result:fullComparison},source:H.fingerprint(src),audit:H.fingerprint(audit),execution:{native:0,old_suites:0,scalar_row_enumeration:0,provider_replay:0,environment_probe:0,ref_mutation:0},qualification:"Static author DATA only; no independent source approval or Lean acceptance is asserted."};
}
