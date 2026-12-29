function verifySource239Current(files,H,U,makeStrict,expectedMembers) {
  const checks=[],interfaces=[];
  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const source=files["draft/OneEightLow111TwelveCompleteSuccessor.lean"];
  const audit=files["draft/OneEightLow111TwelveCompleteSuccessorAudit.lean"];
  const declarations=U.decls(source),literals=U.decls(audit);
  const named=U.decls(files["LITERAL_DEFINITIONS.lean.txt"]);
  const originPaths=["reference/ActualAncestorPhaseClosure.lean","reference/NineMatchedAncestorPorts.lean","reference/SmallSurvivorSource.lean","reference/SmallFourFiniteExit.lean","reference/SmallSevenLowerFour.lean","reference/TwelveMiddleSuccessor.lean","draft/OneEightLow111TwelveCompleteSuccessor.lean"];
  const available=originPaths.flatMap(path=>U.decls(files[path]).filter(d=>d.kind==="def").map(d=>({...d,path})));
  const actual=[];
  for(const d of named){
    const matches=available.filter(x=>x.name===d.name);
    check("definition:"+d.name,matches.length===1&&matches[0].header===d.header&&matches[0].body===d.body,"Exact complete definition from actual supplying source");
    if(matches.length!==1)throw Error("Definition origin "+d.name);
    actual.push(matches[0]);
  }
  const S=makeStrict(U,actual);
  for(const row of expectedMembers){
    const p=H.fingerprint(files[row.path]);
    check("member:"+row.path,p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob_sha1===row.git_blob_sha1,"Complete exact raw source/data member");
  }
  const publics=declarations.filter(d=>d.kind==="theorem"&&!d.private),literalPublics=literals.filter(d=>d.kind==="theorem"&&!d.private);
  check("public_count",publics.length===1&&literalPublics.length===1,"One original17 endpoint and one full literal");
  const p=publics[0],l=literalPublics[0],ph=S.binders(p.header),lh=S.binders(l.header);
  const parent=U.decls(files["reference/SmallSurvivorSource.lean"]).find(d=>d.name==="same_small_low110_surviving_next_support");
  const oh=S.binders(parent.header);
  check("original17_argument_order",eq(ph.args,oh.args)&&ph.args.length===17,"Whole original caller telescope");
  check("literal17_argument_order",eq(ph.args,lh.args)&&lh.args.length===17,"No additional full literal premise");
  check("binder_group_count",ph.groups.length===oh.groups.length&&ph.groups.length===lh.groups.length,"Complete grouped telescope");
  for(let i=0;i<ph.groups.length;i++){
    const a=ph.groups[i],b=oh.groups[i],c=lh.groups[i];
    const original=S.compare(a.type,b.type),literal=S.compare(a.type,c.type);
    check("original_binder:"+a.names.join(","),eq(a.names,b.names)&&a.delimiter===b.delimiter&&original.pass,"Actual original228 binder equality");
    check("literal_binder:"+a.names.join(","),eq(a.names,c.names)&&a.delimiter===c.delimiter&&literal.pass,"Full expanded literal binder equality");
    interfaces.push({kind:"binder",names:a.names,original_pass:original.pass,literal_pass:literal.pass,source_ast:literal.source_ast,literal_ast:literal.literal_ast});
  }
  const result=S.compare(ph.result,lh.result);
  check("entire_result_AST",result.pass,"Entire fully expanded conclusion, including all witnesses/carries/bounds");
  interfaces.push({kind:"result",...result});
  check("full_result_expands25",new Set(result.source_expansions).size===25,"All25 definitions used by the result are expanded");
  const allNames=new Set(actual.map(d=>d.name));
  const literalAtoms=[];function atoms(a){if(a.atom!==undefined)literalAtoms.push(a.atom);else if(a.op==="app"){atoms(a.head);a.args.forEach(atoms);}else if(a.body)atoms(a.body);else if(a.arg)atoms(a.arg);else{atoms(a.left);atoms(a.right);}}
  atoms(result.literal_ast);
  check("literal_no_named_research_predicates",!literalAtoms.some(x=>allNames.has(x)),"Full literal does not hide a named parent or endpoint predicate");
  check("literal_direct_proof",U.compact(l.body)==="by exact "+p.name+" "+ph.args.join(" "),"Direct application supplies all17 original arguments in order");
  check("parent_retained_at_top",S.compare(ph.result,"SmallLow110NextSupport P U W L i ∧ (nextColumns (nextColumns (nextColumns U L) L) L i=12 → ((U (i+1)=4 ∧ SmallFourFiniteSupport P U W L (i+1) 2) ∨ (U (i+1)=5 ∧ TwelveMiddleSupport P U W L (i+1) 3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 → TwelveFiveMaximumFinite P U W L (i+1))) ∨ (U (i+1)=6 ∧ TwelveMiddleSupport P U W L (i+1) 4) ∨ (U (i+1)=7 ∧ SevenLowerFourSupport P U W L (i+1) 5)))").pass,"Independent explicit original-parent and exhaustiveQ12 route contract");
  check("source_imports_exact",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111SmallFourFiniteExit","import OneEightLow111SmallSevenLowerFour","import OneEightLow111TwelveMiddleSuccessor"]),"Only three exact suppliers");
  check("audit_import_exact",eq(audit.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111TwelveCompleteSuccessor"]),"Audit imports the sole source");
  check("no233_route",!source.includes("OneEightLow111ThreeSix")&&!source.includes("TripleNine")&&!source.includes("233"),"No inapplicable triple-nine supplier");
  const sourceCommands=source.split("\n").filter(x=>/^#(?:check|print axioms)\s/.test(x));
  const auditCommands=audit.split("\n").filter(x=>/^#(?:check|print axioms)\s/.test(x));
  check("ordered_source_queries",eq(sourceCommands,["#check "+p.name,"#print axioms "+p.name]),"Exactly2 source outputs");
  check("ordered_audit_queries",eq(auditCommands,["#check "+l.name,"#print axioms "+l.name]),"Exactly2 full literal outputs");
  check("source_namespace",source.includes("namespace P196.Research.OneEightLow111TwelveCompleteSuccessor\n")&&source.endsWith("end P196.Research.OneEightLow111TwelveCompleteSuccessor\n"),"Exact opening and terminal scope");
  check("audit_namespace",audit.includes("namespace P196.Research.OneEightLow111TwelveCompleteSuccessorAudit\n")&&audit.endsWith("end P196.Research.OneEightLow111TwelveCompleteSuccessorAudit\n"),"Exact literal namespace scope");
  check("strict_source_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"),"No implicit new caller variables");
  check("no_proof_escape",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant|unsafe|opaque)\s/m.test(source+"\n"+audit),"No introduced proof holes/axioms or opaque proof bypass");
  const h1=declarations.find(d=>d.name==="twelve_next_four_to_seven"),h2=declarations.find(d=>d.name==="three_maximum_pair_frame");
  check("private_helpers_only",declarations.filter(d=>d.kind==="theorem"&&d.private).length===2&&h1.private&&h2.private,"Two new local composition helpers");
  check("range_helper_arity",U.telescope(h1.header).args.length===7,"No unlisted generic range premise");
  check("frame_helper_arity",U.telescope(h2.header).args.length===6,"Maximum frame alone supplies the new interface");
  const snippets=[
    ["range_original_witness","obtain ⟨base,original,_room,_rows,_q3,_q4,_q5,_q8,q12,_q13,_q14⟩ :="],
    ["range_same_q12","have baseTwo : base=2 := by"],
    ["range_same_selected_base","obtain ⟨returnedBase,lower,upper,_matched,emission⟩ := q12 qTwelve"],
    ["range_exact_emission","change U (i+1)=base+returnedBase at emission"],
    ["maximum_normal_branch","have matchedSix : Matched P W (i+1) 6 ∧ U (i+1)=9 := by"],
    ["maximum_same_six","have six : returnedBase=6 := by omega"],
    ["maximum_upper_exclusion","have impossible : (3:Nat)=4 := upper.1"],
    ["maximum_no_extra_room","have inside : i+1<W := by omega"],
    ["maximum_actual_free_R_bit","rcases nextQChoices with qZero | qOne <;> omega"],
    ["maximum_frame_fields","refine ⟨inside,Or.inr rfl,?_,matchedSix.2,nextT,nextR,\n    lowU,lowT,lowR,highU,highT,nextQ,reflectedRBit⟩"],
    ["maximum_pair_state","exact ⟨6,Or.inr (by decide),matchedSix.1⟩"],
    ["four_original_route","fourSupport.2 (Or.inr qTwelve) four"],
    ["four_same_small","have sameFinite : SmallFourFiniteSupport P U W L (i+1) 2 := by"],
    ["five_same_base","have baseThree : returnedBase=3 := by omega"],
    ["five_whole_support","have sameSupport : TwelveMiddleSupport P U W L (i+1) 3 := by"],
    ["maximum_exact_qnine","change nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 at qNine"],
    ["maximum_gate","have maximum := maximumGate maximumEquality"],
    ["maximum_same_index","have frame := three_maximum_pair_frame P U W L (i+1) maximum"],
    ["finite_exact_two_step_index","P U W L ((i+1)+1) 3 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR\n        frame.1"],
    ["whole_new_maximum_conclusion","exact ⟨maximum,frame.2,frame.1,finite⟩"],
    ["six_same_base","have baseFour : returnedBase=4 := by omega"],
    ["six_whole_support","have sameSupport : TwelveMiddleSupport P U W L (i+1) 4 := by"],
    ["seven_exact_current_route","⟨seven,sevenSupport.2.2 qTwelve seven⟩"]
  ];
  for(const [id,text]of snippets)check("proof_seam:"+id,source.includes(text),"Inspected exact proof application");
  for(const [path,name]of [["reference/SmallFourFiniteExit.lean","same_small_low110_four_finite_high_exit"],["reference/TwelveMiddleSuccessor.lean","same_small_low110_twelve_middle_reduction"],["reference/SmallSevenLowerFour.lean","same_small_low110_seven_reduction"]]){
    const d=U.decls(files[path]).find(d=>d.name===name),h=S.binders(d.header);
    check("supplier_caller:"+name,eq(h.args,ph.args)&&eq(h.groups.map(g=>({names:g.names,delimiter:g.delimiter,type:S.expanded(g.type).ast})),ph.groups.map(g=>({names:g.names,delimiter:g.delimiter,type:S.expanded(g.type).ast}))),"Entire exact original17 application contract");
    check("supplier_application:"+name,source.includes(name+"\n    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state"),"No substituted functions/width/index/premise");
  }
  const finite=U.decls(files["reference/SmallFourFiniteExit.lean"]).find(d=>d.name==="same_small_pair_low010_finite_high_exit");
  check("finite_supplier18",U.telescope(finite.header).args.length===18&&U.telescope(finite.header).result==="SmallPairFirstHighExit P U W L i small","Full retained finite result is used without reproof");
  const auth=JSON.parse(files["SUPPLIER_AUTHORITY.json"]);
  check("supplier_source_pins",auth.imports.every((row,i)=>H.fingerprint(files[["reference/SmallFourFiniteExit.lean","reference/SmallSevenLowerFour.lean","reference/TwelveMiddleSuccessor.lean"][i]]).git_blob_sha1===row.source.git_blob_sha1),"All current exact applied supplier sources");
  check("231_source_peer_bound",H.fingerprint(files["reference/231_CURRENT_SOURCE_PEER.json"]).git_blob_sha1===auth.imports[0].genuine_peer.git_blob_sha1,"Genuine176/18 reused");
  check("232_source_peer_bound",H.fingerprint(files["reference/232_SOURCE_PEER.json"]).git_blob_sha1===auth.imports[1].source_peer.git_blob_sha1,"Prior source peer reused");
  check("232_actual_admission_bound",H.fingerprint(files["reference/232_ADMISSION.json"]).git_blob_sha1===auth.imports[1].actual_admission.git_blob_sha1,"Accepted supplier, no repeat");
  check("238_source_peer_bound",H.fingerprint(files["reference/238_SOURCE_PEER.json"]).git_blob_sha1===auth.imports[2].genuine_peer.git_blob_sha1,"Reviewer's prior254/22 supplier authority disclosed, not repeated");
  check("238_not_claimed_admitted",auth.imports[2].native.includes("PENDING")&&auth.imports[0].native.includes("PENDING"),"Frozen pending-at-assembly qualifications preserved");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-genuine-source239-current-comparisons-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY_NATIVE_REQUIRED",comparisons:checks.length,failed:failed.length,checks,interfaces,result_definition_expansions:[...new Set(result.source_expansions)],no_author130_suite:true,no_prior_source_suite:true,native:0};
}
