function validatePhase47(H,source,bank,apis,core){
 const checks=[];function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const i=H.inspectLeanSource(source);
 ck("source SHA",H.sha256(source)==="42af2555aad963c169729206014e6db37412c08d29b7c2b0c1d06384e9bc4ca4");
 ck("source UTF8 size",H.utf8(source).length===10490);
 ck("single import",JSON.stringify(i.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion"]));
 ck("six full headers",Object.keys(i.declarations).length===6);
 ck("three endpoint audits",i.audits.length===3);
 ck("no admission or external computation",!/\b(sorry|admit|unsafe|native_decide|run_cmd)\b/.test(source)&&!source.includes("#eval"));
 for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ck(line,source.includes(line));
 ck("13 full suppliers",Object.keys(bank).length===13);
 for(const [name,e] of Object.entries(bank)){
  ck(name+" source hash",H.sha256(e.text)===e.sha256);
  ck(name+" UTF8 size",H.utf8(e.text).length===e.utf8_bytes);
  ck(name+" tuple source",e.sha256===e.accepted_tuple.source_sha256);
  ck(name+" direct imports",JSON.stringify(H.inspectLeanSource(e.text).imports)===JSON.stringify(e.accepted_tuple.imports));
  if(name!=="P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion")ck(name+" exact570 row",JSON.stringify(core.pairs[e.ordered_index])===JSON.stringify(e.accepted_tuple));
 }
 ck("15 complete API contracts",apis.length===15);
 for(const a of apis){ck(a.name+" contract hash",H.sha256(a.text)===a.sha256);ck(a.name+" full source inclusion",bank[a.module].text.includes(a.text));}
 const api=n=>apis.find(x=>x.name===n).text;
 ck("11 prior coupled predicates",api("Head12CompleteTrace").split("∧").length===11);
 ck("7 prior phase50 predicates",api("FiftyHeadTrace").split("∧").length===7);
 ck("single supplier choice",(source.match(/returning_phase50_head_exclusions Q h/g)||[]).length===1);
 for(const line of [
 "Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q",
 "exact ⟨hkeep,h50keep,hnew⟩",
 "have htrace := hkeep.2.2.2.2.2.1",
 "have hinner := hkeep.2.2.2.2.2.2.1",
 "h47 h48word h49r h50keep.2.2.2.2.1 h48map",
 "(Z++[4]).headD 0≤8",
 "(hmap : phase48Prefix D=Z++[4])",
 "let c := exitCarry A.reverse 1",
 "(hU : bounded U) (hUne : U≠[])",
 "(hVword : V=N152CarrySeparation.NeutralRunInverse.aligned U 0 1)",
 "(hAword : A=phase46Prefix V)",
 "let r := exitCarry G.reverse 1",
 "obtain ⟨U,h45,hU,hUne,hUr,hUf,h46exact,h47exact⟩ := hinner",
 "Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14]",
 "exitCarry U.reverse 1=0 ∧ exitCarry U 0=1"
 ])ck("literal contract "+line,source.includes(line));
 ck("no added suffix nonempty",!source.includes("G≠[]")&&!source.includes("V≠[]")&&!source.includes("A.tail≠[]"));
 return{schema:"p196-source-text-data-validation/v1",status:"PASS",check_count:checks.length,checks,compiler_calls:0,checker_calls:0,proof_calls:0,numerical_census_calls:0,object_reads:0};
}
