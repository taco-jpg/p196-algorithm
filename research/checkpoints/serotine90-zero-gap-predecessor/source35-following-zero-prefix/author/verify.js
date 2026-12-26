function verifyFollowingZeroPrefix(I) {
  "use strict";
  const U=Function(I.byte_utility.source+";return P196RawDataBytes;")();
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const checks=[];
  const check=(name,condition)=>{checks.push({name,pass:!!condition});if(!condition)throw new Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,n)=>s.split(n).length-1;
  const imports=s=>Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]);
  const projectImports=s=>imports(s).filter(x=>x.startsWith("P196."));
  const header=s=>{const p=s.indexOf("\ntheorem ")+1;return s.slice(p,s.indexOf(" := by",p));};
  const args=h=>{
    const out=[];let depth=0,start=-1;
    for(let p=h.indexOf("\n");p<h.length;p++){
      const c=h[p];
      if(c==="("){if(depth===0)start=p+1;depth++;}
      else if(c===")"){depth--;if(depth===0){const x=h.slice(start,p),i=x.indexOf(":");if(i<0)throw Error("binder colon");out.push(...x.slice(0,i).trim().split(/\s+/));}}
      else if(c===":"&&depth===0)break;
    }
    return out;
  };
  const outerTuple=s=>{const p=s.lastIndexOf("\n  exact ⟨")+10;return s.slice(p,s.indexOf("⟩",p)+1);};
  const tupleTerms=s=>s.replace(/^⟨|⟩$/g,"").split(",").map(x=>x.trim());
  const G=I.files.generic.content,A=I.files.actual.content,GA=I.files.genericAudit.content,AA=I.files.actualAudit.content;
  const API=JSON.parse(I.files.api.content),T=JSON.parse(I.files.types.content),C=JSON.parse(I.files.closure.content),J=JSON.parse(I.files.inverse.content);
  const P=I.parent_files.actual.content,PC=JSON.parse(I.parent_files.closure.content);
  const GM="P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport";
  const AM="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix";
  const PM="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix";
  const GN="nongrowing_zero_interval_of_small_boundaries",AN="actual196_source35_following_zero_prefix",PN="actual196_source35_successor_zero_prefix";
  const foundation=I.sources["P196.Foundations.LychrelDigitSums"];
  check("selected byte utility",identity(I.byte_utility.source).computed_git_blob===I.byte_utility.git_blob);
  for(const [key,f]of Object.entries(I.files)){const z=identity(f.content);check("full selected identity "+key,z.bytes===f.bytes&&z.computed_git_blob===f.git_blob&&z.sha256===f.sha256);}
  for(const [key,f]of Object.entries(I.parent_files)){const z=identity(f.content);check("held parent identity "+key,z.bytes===f.bytes&&z.computed_git_blob===f.git_blob&&z.sha256===f.sha256);}
  check("parent actual source exact",I.parent_files.actual.git_blob==="0b3806d290e42b661de3668edf421c6704ef0d56");
  check("accepted Foundation source exact",identity(foundation).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("eight complete file creations",J.creations.length===8&&J.file_creation_count===8);
  const state={};
  for(const q of J.creations){
    check("complete creation "+q.key,q.before===""&&q.forward.remove===""&&q.forward.insert===q.after);
    check("complete creation inverse "+q.key,q.inverse.remove===q.after&&q.inverse.insert==="");
    check("creation identities "+q.key,identity(q.before).computed_git_blob===q.before_identity.git_blob&&identity(q.after).computed_git_blob===q.after_identity.git_blob);
    check("initial conditional artifact "+q.key,identity(q.after).computed_git_blob===I.conditional_history.files[q.key].git_blob);
    state[q.key]=q.after;
  }
  check("eight strengthening revision stages",J.revisions.length===8&&J.file_revision_stage_count===8);
  let positions=8;
  for(const q of J.revisions){
    check("revision preimage "+q.label,state[q.key]===q.before);
    check("revision literal positions "+q.label,count(q.before,q.find)===q.occurrences&&q.before.split(q.find).join(q.replace)===q.after);
    check("revision full inverse "+q.label,q.forward.remove===q.before&&q.forward.insert===q.after&&q.inverse.remove===q.after&&q.inverse.insert===q.before);
    check("revision identities "+q.label,identity(q.before).computed_git_blob===q.before_identity.git_blob&&identity(q.after).computed_git_blob===q.after_identity.git_blob);
    positions+=q.occurrences;state[q.key]=q.after;
  }
  check("complete16 stages17 positions",J.total_file_stage_count===16&&positions===17&&J.total_file_positions===17);
  for(const [key,s]of Object.entries(state))check("final reconstructed whole file "+key,s===I.files[key].content);
  check("complete selected eight bodies",J.selected.length===8&&J.selected.every(x=>state[x.key]===x.content&&identity(x.content).computed_git_blob===x.git_blob));
  for(const q of J.revisions.slice().reverse()){if(state[q.key]!==q.after)throw Error("reverse preimage");state[q.key]=q.before;}
  for(const q of J.creations.slice().reverse()){if(state[q.key]!==q.after)throw Error("creation reverse preimage");state[q.key]=q.before;}
  check("all eight whole inverses return empty",Object.values(state).every(x=>x===""));
  let componentCount=0;
  for(const c of J.components){
    let previous=null;
    for(const q of c.stages){
      componentCount++;
      check("component full pair "+q.label,q.forward.remove===q.before&&q.forward.insert===q.after&&q.inverse.remove===q.after&&q.inverse.insert===q.before);
      check("component identities "+q.label,identity(q.before).computed_git_blob===q.before_identity.git_blob&&identity(q.after).computed_git_blob===q.after_identity.git_blob);
      if(previous!==null)check("component adjacency "+q.label,previous===q.before);
      previous=q.after;
    }
  }
  check("six complete component stages",componentCount===6&&J.component_stage_count===6);
  check("conditional history retained",J.historical_conditional_creation_inverse==="1cde5e60c6626d3072d7f5cf231c3aa703f557dd"&&I.conditional_history.files.actual.git_blob==="95d32be5770f81a20cec1d5e658ad276ee063742");
  check("generic unchanged across strengthening",I.files.generic.git_blob===I.conditional_history.files.generic.git_blob&&I.files.genericAudit.git_blob===I.conditional_history.files.genericAudit.git_blob);
  check("parent complete source unchanged",P===I.sources[PM]);
  check("new selected source bodies",I.sources[GM]===G&&I.sources[AM]===A);
  check("exact26 project source closure",C.count===26&&C.sources.length===26&&Object.keys(I.sources).length===26);
  check("all24 parent source rows literal",eq(C.sources.slice(0,24),PC.sources));
  check("only two appended source rows",eq(C.sources.slice(24).map(x=>x.module),[GM,AM]));
  const seen=new Set();
  for(const r of C.sources){
    const s=I.sources[r.module],z=identity(s);
    check("recursive source identity "+r.module,z.bytes===r.bytes&&z.computed_git_blob===r.computed_git_blob&&z.sha256===r.sha256);
    check("recursive imports and order "+r.module,eq(projectImports(s),r.imports)&&r.imports.every(x=>seen.has(x)));
    seen.add(r.module);
  }
  const reachable=new Set();const visit=m=>{if(reachable.has(m))return;reachable.add(m);for(const d of projectImports(I.sources[m]))visit(d);};visit(GM);visit(AM);
  check("exact reachable closure",reachable.size===26&&C.sources.every(x=>reachable.has(x.module)));
  check("Std only external import",eq(Array.from(new Set(Object.values(I.sources).flatMap(imports).filter(x=>!x.startsWith("P196.")))),["Std"]));
  check("generic imports only Foundation",eq(imports(G),["P196.Foundations.LychrelDigitSums"]));
  check("actual imports exact parent and generic",eq(imports(A),[PM,GM]));
  for(const sha of ["679145c7099c9b240474804fc64104377522ada9","d4eae666d9f8719a5a9077cfe6d4769f6e12f769","c76a1c50ce7429a4db18aac48aa4a74e439d9063"])
    check("selected effective ancestor "+sha,C.sources.some(x=>x.computed_git_blob===sha));

  for(const [key,s,m,n]of [["generic",G,GM,GN],["actual",A,AM,AN]]){
    const h=header(s),meta=API.modules.find(x=>x.module===m);
    check("complete public type "+key,h===I.headers[key]&&h===T.headers[key]&&h===API.full_public_types[m+"."+n]);
    check("one complete endpoint "+key,(s.match(/^theorem /gm)||[]).length===1&&count(s,"theorem "+n+"\n")===1);
    check("no new support definitions "+key,!/^(?:private )?(?:def|opaque|axiom|unsafe|partial)\b/m.test(s));
    check("ordinary proof source "+key,!/\b(?:sorry|admit|native_decide|run_tac|implemented_by)\b/.test(s));
    check("full axiom-inspection request "+key,count(s,"#print axioms "+n)===1);
    check("exact module namespace "+key,s.includes("\nnamespace "+m+"\n")&&s.endsWith("\nend "+m+"\n"));
    check("source-only pending flag "+key,s.includes("SOURCE_ONLY_NATIVE_PENDING."));
    check("four original proof options "+key,eq(s.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
    check("full argument names "+key,eq(args(h),meta.argument_names));
    check("full argument count "+key,args(h).length===meta.explicit_arguments);
    check("API selected source "+key,meta.source.git_blob===I.files[key].git_blob&&meta.source.bytes===I.files[key].bytes);
  }
  check("generic full11 actual full13",args(header(G)).length===11&&args(header(A)).length===13);
  check("two full endpoints total24",API.full_endpoints===2&&API.explicit_arguments===24&&T.full_endpoints===2&&T.explicit_arguments===24);
  for(const [key,s,m,n,body]of [
    ["generic",GA,GM,GN,"x L a b hx hNG ha hb hBefore hAfter hZeros"],
    ["actual",AA,AM,AN,"k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3"]]){
    const h=I.headers[key].replace("theorem "+n,"example");
    check("audit literal full type "+key,count(s,h+" := by")===1);
    check("audit one complete direct call "+key,count(s,"exact "+m+"."+n+"\n    "+body)===1);
    check("audit selected import and print "+key,imports(s)[0]===m&&count(s,"#print axioms "+m+"."+n)===1);
    check("API full audit identity "+key,API.modules.find(x=>x.module===m).full_audit.git_blob===I.files[key+"Audit"].git_blob);
  }
  check("old complete actual header literal",header(P)===I.parent_header&&T.actual_parent_header===I.parent_header&&API.parent.full_header===I.parent_header);
  check("same13 callers unchanged",header(A).slice(0,header(A).indexOf(" :\n")).replace(AN,PN)===I.parent_header.slice(0,I.parent_header.indexOf(" :\n")));
  const renamed=I.parent_header.replace("theorem "+PN,"theorem "+AN);
  check("old full result retained with one addition",header(A)===renamed+"\n        ∧ "+I.strengthened_following);
  check("new same-following type only two facts appended",I.strengthened_following===I.parent_following.slice(0,-1)+" ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0))");
  check("complete following type metadata",T.actual_parent_following_type===I.parent_following&&T.actual_strengthened_following_type===I.strengthened_following);
  check("exact parent80 constructor",eq(tupleTerms(outerTuple(P)),I.parent_terms)&&I.parent_terms.length===80);
  check("exact new81 constructor and old80 prefix",eq(tupleTerms(outerTuple(A)),[...I.parent_terms,"hFollowingZeros"]));
  const obtain=A.match(/obtain ⟨([^]*?)⟩ :=\n    P196\./);
  check("all80 original terms obtained",!!obtain&&eq(obtain[1].split(",").map(x=>x.trim()),I.parent_terms));
  check("parent full13 called once",count(A,PM+"."+PN+"\n      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3")===1);
  check("80 to81 metadata exact",API.parent_actual_components===80&&API.retained_parent_components===80&&API.actual_components===81);
  check("same two witnesses12 retained facts",API.same_following_witness_selection.retained_constructor_terms===14&&API.same_following_witness_selection.new_constructor_terms===16&&API.same_following_witness_selection.retained_facts===12);
  check("following copy preserves original",A.includes("have hFollowingCopy := hFollowing\n  obtain ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,\n    hxy, hXZeros, hX14, hY18⟩ := hFollowingCopy"));
  check("same16 inner constructor",A.includes("exact ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,\n      hxy, hXZeros, hX14, hY18, hXThree, hYZeros⟩"));
  check("complete new following type in proof",A.includes("have hFollowingZeros : "+I.strengthened_following+" := by"));
  check("other old x witness remains unused",count(A,"_xOther")===1&&count(A,"_hrxOther")===1&&count(A,"_hOtherX18")===1);
  check("no new canonical choice or representative",!/canonical_exists|canonical_predecessor|Classical\.choose|Nonempty\.some/.test(A));
  check("same canonical times",eq(API.canonical_times,{d:"k",r:"k+1",x:"k+2",y:"k+3"}));
  check("unconditional new zero fact metadata",API.same_following_witness_selection.new_facts[1]==="∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0");
  check("actual admissible generic row and genuine NG clock",G.includes("(hx : Admissible L x) (hNG : carry x L = 0)"));
  check("generic two boundary guards",G.includes("(ha : 0 < a) (hb : b < L)")&&G.includes("(hBefore : x (a-1) ≤ 8) (hAfter : x b ≤ 8)"));
  check("generic exact zero premise",G.includes("(hZeros : ∀ j, a ≤ j → j < b → x j = 0)"));
  check("generic genuine physical output",I.headers.generic.endsWith("∀ j, a ≤ j → j < b → nextColumns x L j = 0"));
  check("empty interval permitted",!I.headers.generic.includes("a < b")&&!I.headers.generic.includes("a ≤ b"));
  check("previous boundary or zero exhaustive",G.includes("by_cases hEq : j = a")&&G.includes("hZeros (j-1) (by omega) (by omega)"));
  check("following boundary or zero exhaustive",G.includes("by_cases hEq : j+1 = b")&&G.includes("hZeros (j+1) (by omega) (by omega)"));
  check("physical previous carry bounded",G.includes("carry_bounded x L hx.2.2.1 (j-1) (by omega)"));
  check("actual preceding low recurrence",G.includes("(folded_carry_transition x L (j-1) (by omega) hx.2.2.2.1).1"));
  check("low index normalized before deduction",G.indexOf("rw [hPreviousIndex] at hPreviousCell")<G.indexOf("have hLow : carry x j = 0"));
  check("physical following reflected carry bounded",G.includes("carry_bounded x L hx.2.2.1 (L-1-(j+1)) (by omega)"));
  check("actual following reflected recurrence",G.includes("(folded_carry_transition x L (j+1) (by omega) hx.2.2.2.1).2"));
  check("correct high cut",G.includes("have hHigh : carry x (L-(j+1)) = 0 := by omega"));
  check("correct subtracted index normalization",G.includes("have hReflect : L-1-j = L-(j+1) := by omega"));
  check("accepted NG emission at active j",G.includes("folded_emission_no_overflow x L j hjL hx.2.2.2.1 hNG"));
  check("complete zero substitutions",G.includes("rw [hZero, hLow, hReflect, hHigh] at hEmission\n  omega"));
  check("no new finite search tactic",!/\b(?:interval_cases|decide|native_decide|fin_cases)\b/.test(G+A));
  for(const n of ["carry_bounded","folded_carry_transition","folded_delay_update","folded_emission_no_overflow","folded_emission_overflow","canonical_admissible"])
    check("accepted public declaration "+n,new RegExp("^theorem "+n+"\\b","m").test(foundation));

  check("r admissibility uses supplied canonical r",A.includes("NormalizationBridge.canonical_admissible (orbit 196 (k+1)) r W hr"));
  check("physical r low2 bound",A.includes("carry_bounded (columnSum r W) W hrAdm.2.2.1 2 (by omega)"));
  check("physical r low3 recurrence",A.includes("(folded_carry_transition (columnSum r W) W 2 (by omega)\n      hrAdm.2.2.2.1).1"));
  check("closed low3 index normalized",A.includes("change carry (columnSum r W) 3 =\n    (columnSum r W 2+carry (columnSum r W) 2)/10 at hRLowThreeCell"));
  check("supplied r2 rewritten before deduction",A.includes("rw [hr2] at hRLowThreeCell\n  have hRLowThree : carry (columnSum r W) 3 = 1 := by omega"));
  check("r3 from the old nine prefix",A.includes("have hRThree : columnSum r W 3 = 9 := hRNines 3 (by omega) (by omega)"));
  check("actual delayed cell2",A.includes("folded_delay_update (columnSum r W) W 2 (by omega)\n    hrAdm.2.2.2.1"));
  check("nondefinitional subtraction explicit",A.includes("have hReflect : W-1-2 = W-3 := by omega"));
  check("original caller high3 used directly",A.includes("rw [hr2, hReflect, hrHigh3] at hDelay"));
  check("delayed digit6 explicit",A.includes("change extended (columnSum r W) W (W-3) = (15+1)%10 at hDelay")&&A.includes("have hDelaySix : extended (columnSum r W) W (W-3) = 6 := by omega"));
  check("physical growing emission at3",A.includes("folded_emission_overflow (columnSum r W) W 3\n    (by omega) hrG"));
  check("SAME selected r-to-x join",A.includes("rw [hrx 3 (by omega), hRThree, hRLowThree, hDelaySix] at hEmission"));
  check("derived SAME x3=6",A.includes("have hXThree : columnSum x (W+1) 3 = 6 := by omega"));
  check("right boundary derived from the full retained disjunction",A.includes("have hAfter : columnSum x (W+1) i ≤ 8 := by\n    rcases hCombined with hFourteen | hEighteen"));
  check("first14 uses SAME hX14",A.includes("have hZero := hX14 hFourteen.1\n      omega"));
  check("first18 reuses existing SAME y equation",A.includes("have hYCopy := hY18 hEighteen.1\n      obtain ⟨_, _, _, _, hYValue, _, hYUpper, _⟩ := hYCopy"));
  check("first18 small bound derived",A.includes("have hXSmall : columnSum x (W+1) i ≤ 6 := by omega"));
  check("left boundary exactly4-1",A.includes("have hBefore : columnSum x (W+1) (4-1) ≤ 8 := by\n    change columnSum x (W+1) 3 ≤ 8"));
  check("new y zero interval unconditional",A.includes("have hYZeros :\n      ∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0 := by")&&!A.includes("have hYZeros : columnSum v V i = 18"));
  check("generic uses SAME x and exact existing bounds",A.includes("nongrowing_zero_interval_of_small_boundaries\n      (columnSum x (W+1)) (W+1) 4 i hxAdm hxNG (by omega) (by omega)\n      hBefore hAfter hXZeros"));
  check("SAME full x-to-y join at each active zero",A.includes("have hZero := hZeroOutputs j hj4 hji\n    rw [hxy j (by omega)] at hZero\n    exact hZero"));
  check("no repeated prior yi theorem",!A.includes("small_column_after_zero_next_profile")&&count(A,"folded_emission_no_overflow")===0);
  check("ground low3/delay arithmetic",Math.floor(15/10)===1&&Math.floor(16/10)===1&&(15+1)%10===6&&(9+1)%10+6===6);
  check("generic small coefficient threshold",8+1<10&&0%10+0%10===0);
  check("right-end bound consequence",2*7>13&&2*6<=13&&0<=8&&6<=8);
  const notes=I.files.notes.content;
  check("bounded duplicate qualification",notes.includes("bounded duplicate check, not an exhaustive repository absence claim"));
  for(const n of ["next_zero_no_overflow","zero_column_carries","simultaneous_zero_interval","zero_core_extends"])
    check("held zero API considered "+n,new RegExp("^theorem "+n+"\\b","m").test(foundation)&&notes.includes(n));
  check("unconditional strengthening disclosed",notes.includes("Root proposed the two-arm strengthening")&&notes.includes("does not add a first14 or first18 caller assumption"));
  check("exact selected source status",API.status==="SOURCE_ONLY_NATIVE_PENDING"&&T.status===API.status&&C.status===API.status&&J.status===API.status);
  check("runtime authority remains null",Object.entries(API.verification).filter(([k])=>k!=="author_source_checks").every(([,v])=>v===null)&&T.runtime===null&&C.runtime===null&&J.runtime===null);
  check("source-only operation record",I.operations.source_text_and_integrity_checks===true&&Object.entries(I.operations).filter(([k])=>k!=="source_text_and_integrity_checks").every(([,v])=>v===false));
  return {
    schema:"p196-source35-following-zero-prefix-author-checks-v1",status:"PASS",checks_passed:checks.length,checks,
    scope:{new_modules:2,full_endpoints:2,explicit_arguments:[11,13],total_arguments:24,project_source_closure:26,retained_parent_components:80,new_components:81,same_following_terms:[14,16],file_creations:8,file_revision_stages:8,file_positions:17,component_stages:6},
    operations:I.operations,
    qualification:"Pure-JS source, literal-interface, arithmetic-constant and inverse checks only. No Lean, native, controller or provider execution. Formal verification remains pending."
  };
}
