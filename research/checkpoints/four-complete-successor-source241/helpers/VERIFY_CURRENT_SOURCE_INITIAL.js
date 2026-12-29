function currentSource241Checks(source,audit,interfaceResult,pins,helperFiles){
 const rows=interfaceResult.rows.map(x=>({...x,scope:"new241 full17 literal interface"}));
 const check=(name,pass)=>rows.push({name,pass:!!pass});
 const imports=[...source.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]);
 check("exact three qualified supplier imports",JSON.stringify(imports)===JSON.stringify(["OneEightLow111SmallSevenLowerFour","OneEightLow111SmallFourFiniteExit","OneEightLow111FourMiddleSuccessor"]));
 check("one original17 public theorem only",([...source.matchAll(/^theorem /gm)]).length===1);
 check("one full original17 literal theorem only",([...audit.matchAll(/^theorem literal_/gm)]).length===1);
 check("only two isolated private Nat selector helpers",([...source.matchAll(/^private theorem /gm)]).length===2&&source.includes("private theorem narrowed_base_cases (base : Nat)")&&source.includes("private theorem four_route_selected_three (q small : Nat)"));
 check("no new row helper or finite-existence proof copied",!/^private theorem (row_|.*finite|.*raw_step)/m.test(source));
 check("all omega calls confined to the two scalar helpers",(source.match(/\bomega\b/g)||[]).length===2&&source.slice(source.indexOf("theorem same_small_low110_four_complete_successor")).indexOf("omega")<0);
 check("old finite-return theorem applied exactly once",(source.match(/\bsame_small_low110_four_finite_high_exit\b/g)||[]).length===1);
 check("accepted232 narrowing applied exactly once",(source.match(/\bsame_small_low110_seven_reduction\b/g)||[]).length===1);
 check("middle generic support applied only at actual bases4 and5",source.includes("same_four_middle_low011_support P U W L (i+1) 4")&&source.includes("same_four_middle_low011_support P U W L (i+1) 5")&&(source.match(/\bsame_four_middle_low011_support\b/g)||[]).length===2);
 check("entire original parent returned unchanged",source.includes("refine ⟨narrowing.1,?_⟩"));
 check("Q4 remains a conclusion guard",source.includes("(nextColumns (nextColumns (nextColumns U L) L) L i=4 →\n        FourCompleteSuccessor P U W L i)"));
 check("exact narrowed SAME-range retained",source.includes("SmallMatchedNextRange P U W j 1 3 5 ∧")&&source.includes("refine ⟨narrowed,?_⟩"));
 check("matched3 U4 finite3/6 branch retained",source.includes("Matched P W j 3 ∧ U j=4 ∧ SmallFourFiniteSupport P U W L j 3"));
 check("matched4 U5 full middle branch retained",source.includes("Matched P W j 4 ∧ U j=5 ∧ FourMiddleSupport P U W L j 4"));
 check("matched5 U6 full middle branch retained",source.includes("Matched P W j 5 ∧ U j=6 ∧ FourMiddleSupport P U W L j 5"));
 check("SAME selected witness carried through all three branches",source.includes("obtain ⟨selectedBase,lower,upper,matched,emission⟩ := narrowed")&&(source.match(/subst selectedBase/g)||[]).length===3&&(source.match(/⟨matched,u/g)||[]).length===3);
 check("middle inlets reuse actual parent low011 and room",source.includes("obtain ⟨_oldBase,_oldData,room,rows,_otherParent⟩ := retained")&&source.includes("obtain ⟨lowU,lowT,lowR,_otherRows⟩ := rows")&&source.includes("⟨room,Or.inl rfl,matched,uFive,lowU,lowT,lowR⟩")&&source.includes("⟨room,Or.inr rfl,matched,uSix,lowU,lowT,lowR⟩"));
 check("exact old17 arguments supplied to232",source.includes("P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state"));
 check("literal exact same17 application",audit.includes("exact same_small_low110_four_complete_successor\n    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state"));
 for(const [role,text,name] of [["source",source,"same_small_low110_four_complete_successor"],["audit",audit,"literal_same_small_low110_four_complete_successor"]]){
  const commands=[...text.matchAll(/^(#check|#print axioms)\s+(\S+)\s*$/gm)].map(x=>x[1]+" "+x[2]);
  check(role+" exact ordered2 commands",JSON.stringify(commands)===JSON.stringify(["#check "+name,"#print axioms "+name]));
  check(role+" explicit no-autoImplicit/no-async/8M options",text.includes("set_option autoImplicit false")&&text.includes("set_option Elab.async false")&&text.includes("set_option maxHeartbeats 8000000"));
  check(role+" no proof admission/axiom escape",!/\b(?:sorry|admit|native_decide|sorryAx)\b/.test(text)&&!/^axiom\b/m.test(text)&&!/^unsafe\b/m.test(text));
  check(role+" final LF",text.endsWith("\n"));
 }
 check("all23 custom definitions expanded in current result/state",interfaceResult.used_definitions.length===23);
 check("full literal has no surviving custom predicate aliases",interfaceResult.used_definitions.every(n=>!new RegExp("\\b"+n+"\\b").test(audit)));
 check("current literal retains full LowerMismatch expansion",audit.includes("(((carry P) (((i + 1) + 1) + 1)) = 1)")||audit.includes("((carry P)"));
 check("current literal contains all retained boundary constants",["14","15","17","18","20","23","29"].every(n=>new RegExp("\\b"+n+"\\b").test(audit)));
 check("source and audit module identities agree",audit.startsWith("import OneEightLow111FourCompleteSuccessor\n")&&source.includes("namespace P196.Research.OneEightLow111FourCompleteSuccessor\n"));
 check("builder and verifier are separate DATA implementations",helperFiles.builder.includes("literalDeclaration")&&helperFiles.builder.includes("replaceFree")&&helperFiles.verifier.includes("makeDefinitions")&&helperFiles.verifier.includes("canonicalAst"));
 check("current source remains exactly frozen draft pin",pins.source.git_blob_sha1==="8c67f93aab7db734ffd383580253a6595637e14a");
 check("current audit remains exactly frozen draft pin",pins.audit.git_blob_sha1==="75f64bbfc610eafa0512bfddc9597e789d87519a");
 return{schema:"p196-source241-current-author-data-v1",status:rows.every(x=>x.pass)?"PASS_SOURCE_ONLY_REQUIRES_INDEPENDENT_REVIEW":"AUTHOR_FINDING",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,used_definitions:interfaceResult.used_definitions,source_binders:interfaceResult.source_binders,literal_binders:interfaceResult.literal_binders,native:0,old_source_suites:0,old_scalar_suites:0,self_independent_review:false};
}