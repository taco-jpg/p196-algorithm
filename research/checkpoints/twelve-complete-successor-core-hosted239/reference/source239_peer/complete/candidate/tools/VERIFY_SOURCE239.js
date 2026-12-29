function verifySource239(files,H){
 const checks=[],c=(id,pass,data)=>checks.push({id,pass:!!pass,...(data===undefined?{}:{data})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const U=new Function(files["tools/TYPE_UTILITIES.js"]+"\nreturn {decls,telescope,leanTypeAST,eraseScopedLiteralLets,balanced};")();
 const defSources=["reference/ActualAncestorPhaseClosure.lean","reference/NineMatchedAncestorPorts.lean","reference/SmallSurvivorSource.lean","reference/SmallFourFiniteExit.lean","reference/SmallSevenLowerFour.lean","reference/TwelveMiddleSuccessor.lean","draft/OneEightLow111TwelveCompleteSuccessor.lean"];
 const defs=[],seen=new Map();for(const path of defSources)for(const d of U.decls(files[path]).filter(d=>d.kind==="def")){if(seen.has(d.name)){c("same_duplicate_definition:"+d.name,seen.get(d.name).block===d.block);continue;}seen.set(d.name,{...d,path});defs.push(d);}
 const S=new Function(files["tools/STRICT_TYPE_UTILITIES.js"]+"\nreturn makeStrictReview;")()(U,defs);
 const R=new Function(files["tools/RENDER_LITERAL.js"]+"\nreturn renderStrictType;")();
 const source=files["draft/OneEightLow111TwelveCompleteSuccessor.lean"],audit=files["draft/OneEightLow111TwelveCompleteSuccessorAudit.lean"];
 const ds=U.decls(source),pub=ds.filter(d=>d.kind==="theorem"&&!d.private),lit=U.decls(audit).filter(d=>d.kind==="theorem"&&!d.private);
 c("source_whole_pin",H.fingerprint(source).git_blob_sha1==="60e8ea16d8b4961fa01e8100abe5ec48b96a9aba");
 c("full_audit_whole_pin",H.fingerprint(audit).git_blob_sha1==="bfe1518e4f2fc83e95c819f3fc6abf026abd25e5");
 c("three_exact_direct_imports",eq(source.match(/^import .+$/gm),["import OneEightLow111SmallFourFiniteExit","import OneEightLow111SmallSevenLowerFour","import OneEightLow111TwelveMiddleSuccessor"]));
 c("audit_sole_target_import",eq(audit.match(/^import .+$/gm),["import OneEightLow111TwelveCompleteSuccessor"]));
 c("one_public_original17",pub.length===1&&pub[0].name==="same_small_low110_twelve_complete_successor");
 c("one_full_literal",lit.length===1&&lit[0].name==="literal_"+pub[0].name);
 c("two_private_helpers",ds.filter(d=>d.kind==="theorem"&&d.private).length===2);
 c("two_new_definitions",ds.filter(d=>d.kind==="def").length===2);
 const sh=S.binders(pub[0].header),lh=S.binders(lit[0].header),parent=U.decls(files["reference/TwelveMiddleSuccessor.lean"]).find(d=>d.name==="same_small_low110_twelve_middle_reduction"),ph=S.binders(parent.header);
 c("exact17_argument_order",sh.args.length===17&&eq(sh.args,ph.args)&&eq(sh.args,lh.args));
 c("original_telescope_group_count",sh.groups.length===ph.groups.length&&lh.groups.length===sh.groups.length);
 for(let k=0;k<sh.groups.length;k++){
  c("original_input_names:"+k,eq(sh.groups[k].names,ph.groups[k].names));
  c("original_input_full_type:"+k,S.compare(sh.groups[k].type,ph.groups[k].type).pass);
  c("literal_input_full_type:"+k,S.compare(sh.groups[k].type,lh.groups[k].type).pass);
 }
 const result=S.compare(sh.result,lh.result);
 c("whole_result_full_literal_alpha_equivalent",result.pass);
 c("all_custom_result_definitions_expanded",result.literal_expansions.length===0);
 c("all_custom_state_definitions_expanded",S.expanded(lh.groups.at(-1).type).expansions.length===0);
 const expanded=S.expanded(sh.result),oldParent=S.expanded("SmallLow110NextSupport P U W L i");
 c("whole_original228_left_conjunct_retained",expanded.ast.op==="∧"&&eq(expanded.ast.left,oldParent.ast));
 const gen=new Function(files["tools/GENERATE_AUDIT.js"]+"\nreturn generate239Audit;")();
 c("exact_full_audit_generation",gen(source,U,S,R)===audit);
 c("literal_uses_all17_arguments",lit[0].body.trim()==="by\n  exact same_small_low110_twelve_complete_successor "+sh.args.join(" "));
 const sourceCommands=source.match(/^#(?:check|print axioms) .+$/gm)||[],auditCommands=audit.match(/^#(?:check|print axioms) .+$/gm)||[];
 c("source_two_ordered_commands",eq(sourceCommands,["#check "+pub[0].name,"#print axioms "+pub[0].name]));
 c("audit_two_ordered_commands",eq(auditCommands,["#check literal_"+pub[0].name,"#print axioms literal_"+pub[0].name]));
 c("source_delimiters_balanced",U.balanced(source));c("audit_delimiters_balanced",U.balanced(audit));
 c("no_unproved_declaration",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
 c("strict_flags_retained",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&!/set_option (?:linter|warningAsError)/.test(source));
 c("no_global_or_canonical_export",pub.every(d=>!/(?:Global|Canonical|FutureBoundary)/.test(d.header)));
 const body=pub[0].body,callTail="P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state";
 for(const name of ["same_small_low110_four_finite_high_exit","same_small_low110_twelve_middle_reduction","same_small_low110_seven_reduction"]){
  const supplier=defSources.flatMap(p=>U.decls(files[p])).find(d=>d.name===name);
  c("complete_supplier_header17:"+name,!!supplier&&U.telescope(supplier.header).args.length===17);
  c("one_same_original_application:"+name,body.split(name).length-1===1&&body.includes(name+"\n    "+callTail));
 }
 c("full_parent_returned_before_guard",body.includes("refine ⟨fourSupport.1,?_⟩\n  intro qTwelve"));
 c("four_same_small2_support",body.includes("fourSupport.2 (Or.inr qTwelve) four")&&body.includes("simpa only [smallTwo] using finite"));
 c("five_same_base3_support",body.includes("middleSupport.2 qTwelve (Or.inl five)")&&body.includes("have baseThree : returnedBase=3"));
 c("six_same_base4_support",body.includes("middleSupport.2 qTwelve (Or.inr six)")&&body.includes("have baseFour : returnedBase=4"));
 c("seven_same_base5_full_support",body.includes("sevenSupport.2.2 qTwelve seven"));
 c("complete_finite3_6_application",body.includes("same_small_pair_low010_finite_high_exit\n      P U W L ((i+1)+1) 3 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR\n        frame.1"));
 const finite=U.decls(files["reference/SmallFourFiniteExit.lean"]).find(d=>d.name==="same_small_pair_low010_finite_high_exit");
 c("finite_supplier18_complete",U.telescope(finite.header).args.length===18);
 c("maximum_guard_internal_not_caller",sh.args.length===17&&!sh.args.includes("qNine")&&body.includes("intro qNine")&&body.includes("maximumGate maximumEquality"));
 c("support_preserved_before_destructuring",body.includes("have supportCopy := sameSupport")&&body.includes("supportCopy"));
 c("maximum_full_ports_retained",body.includes("exact ⟨maximum,frame.2,frame.1,finite⟩"));
 const frame=ds.find(d=>d.name==="three_maximum_pair_frame");
 c("frame_exact_noncanonical_low010",frame.header.includes("SmallPairNineFrame P U W L (i+1) 3 ∧ Matched P W (i+1) 6"));
 c("frame_actual_reflected_R_free_bit",frame.body.includes("nextQChoices")&&frame.body.includes("nextQ,reflectedRBit")&&frame.body.includes("have reflectedRBit :"));
 c("frame_upper_base4_excluded_only_by_base3",frame.body.includes("have impossible : (3:Nat)=4 := upper.1"));
 c("frame_width_derived_from_retained_room",frame.body.includes("have inside : i+1<W := by omega"));
 c("no_233_triple_nine_substitution",!source.includes("ThreeSixRunState")&&!source.includes("SmallThreeTripleNine"));
 const max=ds.find(d=>d.name==="TwelveFiveMaximumFinite");
 c("max_retains_whole_maximum_and_finite_witness",["TwelveMiddleMaximum P U W L i 3","Matched P W (i+1) 6","SmallPairNineFrame P U W L (i+1) 3","SmallPairFirstHighExit P U W L (i+1) 3"].every(x=>max.body.includes(x)));
 const complete=ds.find(d=>d.name==="TwelveCompleteSuccessorSupport");
 c("all_four_same_successor_cases",["U j=4 ∧ SmallFourFiniteSupport P U W L j 2","U j=5 ∧ TwelveMiddleSupport P U W L j 3","U j=6 ∧ TwelveMiddleSupport P U W L j 4","U j=7 ∧ SevenLowerFourSupport P U W L j 5"].every(x=>complete.body.includes(x)));
 c("complete_support_has_no_extra_current_Q_guard",complete.body.includes("(Q i=12 →")&&!complete.body.includes("Q i=9"));
 c("U5_maximum_bridge_is_conditional",complete.body.includes("(Q j=9 → TwelveFiveMaximumFinite P U W L j)"));
 c("definition_set_exact",files["LITERAL_DEFINITIONS.lean.txt"]===defs.map(d=>d.block).join("\n\n")+"\n");
 for(const d of defs)c("definition_provenance:"+d.name,seen.get(d.name).block===d.block);
 for(const[path,sha]of [
  ["reference/SmallFourFiniteExit.lean","a1e97249ff152636b73c38f67d574e0e5677bf2e"],
  ["reference/SmallSevenLowerFour.lean","7c1bd11bc41ec5dfd63e5e7e73283edd30d8deae"],
  ["reference/TwelveMiddleSuccessor.lean","e6be8d7f5f88fa546dcbdecdf31cfe88a51a8a4d"],
  ["reference/SmallSurvivorSource.lean","1a17abdd414655d401c1c4517140ec49e3f2457f"],
  ["reference/231_CURRENT_SOURCE_PEER.json","91a9289a4b9e7feefe41847756f23bc1ed3d1e1e"],
  ["reference/232_SOURCE_PEER.json","ec2056642382c300827e5573330ec18671948d97"],
  ["reference/238_SOURCE_PEER.json","be3a6a74217aa1d2b8b4564e1936e92f74492c27"],
  ["reference/232_ADMISSION.json","31a8832043f06475263ce94bc84a110d925b35c6"],
  ["reference/228_ADMISSION.json","90c0e2b005f8568e6dbef48e29d0daeea483b4d5"]])c("whole_reference:"+path,H.fingerprint(files[path]).git_blob_sha1===sha);
 return{schema:"p196-source239-current-author-interface-data-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_STATIC_INTERFACE_EVIDENCE":"CURRENT_CHECK_FAILURE",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
 public_interfaces:[{name:pub[0].name,args:sh.args,arity:17,source_header:pub[0].header,full_literal:H.fingerprint(audit),result_expansion_definitions:[...new Set(expanded.expansions)],result_AST_sha256:H.fingerprint(JSON.stringify(expanded.ast)).sha256}],
 source_commands:sourceCommands,audit_commands:auditCommands,new_native_calls:0,old_source_suites:0,provider_runs:0,environment_probes:0,ref_mutations:0};
}
