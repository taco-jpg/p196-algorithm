function verifyUnconditionalFollowingZeroPeer(P) {
  "use strict";
  const I=JSON.parse(P.author_input.raw), IDX=JSON.parse(P.index.raw);
  const U=Function(I.byte_utility.source+";return P196RawDataBytes;")();
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const rows=[]; const check=(name,ok)=>{rows.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const occ=(s,t)=>s.split(t).length-1;
  const f=I.files, p=I.parent_files;
  const G=f.generic.content,A=f.actual.content,GA=f.genericAudit.content,AA=f.actualAudit.content,PA=p.actual.content;
  const API=JSON.parse(f.api.content),T=JSON.parse(f.types.content),C=JSON.parse(f.closure.content),J=JSON.parse(f.inverse.content);
  const PC=JSON.parse(p.closure.content);
  const GM="P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport";
  const AM="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix";
  const PM="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix";
  const GN="nongrowing_zero_interval_of_small_boundaries",AN="actual196_source35_following_zero_prefix",PN="actual196_source35_successor_zero_prefix";
  const imports=s=>Array.from(s.matchAll(/^import ([^\r\n]+)$/gm),m=>m[1]);
  function publicHeader(s,name){
    const marker="theorem "+name+"\n",start=s.indexOf(marker),end=s.indexOf(" := by",start);
    if(start<0||end<0||occ(s,marker)!==1)throw Error("public header "+name);
    return s.slice(start,end);
  }
  function binders(h){
    let depth=0,start=-1,split=-1;const groups=[];
    for(let j=h.indexOf("\n")+1;j<h.length;j++){
      if(h[j]==="("){if(depth===0)start=j;depth++;}
      else if(h[j]===")"){depth--;if(depth===0)groups.push(h.slice(start,j+1));}
      else if(h[j]===":"&&depth===0){split=j;break;}
    }
    if(split<0)throw Error("public result split");
    const names=groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));
    return {groups,names,prefix:h.slice(h.indexOf("\n"),split+1),result:h.slice(split+1)};
  }
  function outer(s){
    const all=Array.from(s.matchAll(/^  exact ⟨([^\r\n]*)⟩$/gm),m=>m[1]);
    if(all.length!==1)throw Error("outer constructor count");
    return all[0].split(",").map(x=>x.trim());
  }
  function identityRecord(name,raw,rec){
    const z=id(raw);
    check(name,z.computed_git_blob===(rec.git_blob||rec.computed_git_blob)&&z.bytes===rec.bytes&&z.sha256===rec.sha256);
  }
  identityRecord("complete author input is immutable64ff",P.author_input.raw,P.author_input);
  identityRecord("complete submitted index is immutable03fb",P.index.raw,P.index);
  identityRecord("complete author verifier is immutable d56c",P.author_verifier.raw,P.author_verifier);
  identityRecord("complete author results immutable efae",P.author_results.raw,P.author_results);
  check("hard selected input/index anchors",P.author_input.git_blob==="64ff7f43a0b44127e6be45e7012bd8aff13da7d1"&&P.index.git_blob==="03fba4d2e40927ee198414e68f1d1962446694ca");
  check("hard selected source anchors",f.generic.git_blob==="d5d4cc1663377a22aee4c07ff1a657e694c089bc"&&f.actual.git_blob==="e5de27624368c473481a2e5418f554f9a138598d");
  check("hard selected full audits",f.genericAudit.git_blob==="d84d2f053dda90448b9075e84f0207f3c908d061"&&f.actualAudit.git_blob==="0dc6b955339abad7902b3c48bc11226015d90ad2");
  for(const [k,v]of Object.entries(f))identityRecord("selected whole file "+k,v.content,v);
  for(const [k,v]of Object.entries(p))identityRecord("unchanged whole parent file "+k,v.content,v);
  check("single completed author execution retained",P.author_reproduction.status==="EXACT"&&P.author_reproduction.checks===287&&P.author_reproduction.execution_count===1);
  check("recorded reproduced result exact",P.author_reproduction.result_raw===P.author_results.raw);
  check("author287 all checks passed",JSON.parse(P.author_results.raw).checks_passed===287&&JSON.parse(P.author_results.raw).checks.every(x=>x.pass));
  check("author verifier calls the declared entry",P.author_verifier.raw.startsWith("function verifyFollowingZeroPrefix(I) {")&&IDX.author.entry==="verifyFollowingZeroPrefix");
  check("no runtime authority inferred from author reproduction",P.author_reproduction.native_execution===false&&P.author_reproduction.python_execution===false);

  const seen=new Set(), graph={};
  for(const r of C.sources){
    const source=I.sources[r.module]; if(typeof source!=="string")throw Error("missing source "+r.module);
    identityRecord("complete DAG source "+r.module,source,r);
    const deps=imports(source).filter(x=>x.startsWith("P196."));
    check("DAG imports/topological order "+r.module,eq(deps,r.imports)&&deps.every(x=>seen.has(x)));
    check("DAG unique module "+r.module,!seen.has(r.module)); seen.add(r.module);graph[r.module]=deps;
  }
  const reached=new Set();function walk(m){if(reached.has(m))return;if(!graph[m])throw Error("unclosed dependency");reached.add(m);graph[m].forEach(walk);}
  walk(GM);walk(AM);
  check("exact26-source reachable closure",seen.size===26&&reached.size===26&&Object.keys(I.sources).length===26&&C.count===26);
  check("unchanged24 parent closure records",PC.sources.length===24&&eq(C.sources.slice(0,24),PC.sources));
  check("two appended source records only",eq(C.sources.slice(24).map(x=>x.module),[GM,AM]));
  check("all external imports Std only",eq([...new Set(Object.values(I.sources).flatMap(imports).filter(x=>!x.startsWith("P196.")))],["Std"]));
  check("new generic only accepted Foundation",eq(imports(G),["P196.Foundations.LychrelDigitSums"]));
  check("new actual exact parent plus generic",eq(imports(A),[PM,GM]));
  check("unchanged parent theorem source",p.actual.git_blob==="0b3806d290e42b661de3668edf421c6704ef0d56"&&I.sources[PM]===PA);
  check("corrected ancestors retained",["679145c7099c9b240474804fc64104377522ada9","d4eae666d9f8719a5a9077cfe6d4769f6e12f769","c76a1c50ce7429a4db18aac48aa4a74e439d9063"].every(pin=>C.sources.some(x=>x.computed_git_blob===pin)));
  check("new pair excluded from frozen22",P.fixed22_modules.length===22&&!P.fixed22_modules.includes(GM)&&!P.fixed22_modules.includes(AM));

  const gH=publicHeader(G,GN),aH=publicHeader(A,AN),pH=publicHeader(PA,PN);
  const gB=binders(gH),aB=binders(aH),pB=binders(pH);
  check("generic full11 binders",eq(gB.names,["x","L","a","b","hx","hNG","ha","hb","hBefore","hAfter","hZeros"]));
  check("actual full13 binders",eq(aB.names,["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"]));
  check("complete actual caller bytes unchanged",aB.prefix===pB.prefix&&eq(aB.groups,pB.groups));
  check("two endpoints total24",API.full_endpoints===2&&T.full_endpoints===2&&API.explicit_arguments===24&&T.explicit_arguments===24);
  for(const [key,source,audit,module,name,header,args]of[
    ["generic",G,GA,GM,GN,gH,gB.names],["actual",A,AA,AM,AN,aH,aB.names]]){
    const row=API.modules.find(x=>x.module===module);
    check("full API/header/type correspondence "+key,row&&API.full_public_types[module+"."+name]===header&&T.headers[key]===header&&I.headers[key]===header);
    check("API source/audit/arity "+key,row.source.git_blob===f[key].git_blob&&row.full_audit.git_blob===f[key+"Audit"].git_blob&&row.explicit_arguments===args.length&&eq(row.argument_names,args));
    check("exact one theorem and ordinary namespace "+key,(source.match(/^theorem /gm)||[]).length===1&&source.includes("\nnamespace "+module+"\n")&&source.endsWith("end "+module+"\n"));
    check("complete audit example "+key,occ(audit,header.replace("theorem "+name,"example")+" := by")===1);
    check("audit exact full direct application "+key,audit.includes("  exact "+module+"."+name+"\n    "+args.join(" "))&&occ(audit,"\nexample\n")===1);
    check("audit opens literal source namespaces "+key,eq(audit.match(/^open .+$/gm)||[],source.match(/^open .+$/gm)||[]));
    check("full source/audit axiom print requests "+key,occ(source,"#print axioms "+name)===1&&occ(audit,"#print axioms "+module+"."+name)===1);
    check("proof options remain ordinary fixed bounds "+key,eq(source.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
    check("no admitted or custom proof mechanism "+key,!/\b(sorry|admit|native_decide|run_tac|implemented_by|norm_num|by_contra)\b/.test(source)&&!/^ *(axiom|opaque|unsafe|partial)\b/m.test(source));
    check("no new support definitions "+key,!/^(private )?(def|abbrev|instance)\b/m.test(source));
  }
  check("type support map empty",Array.isArray(T.support_definitions)&&T.support_definitions.length===0);
  check("generic physical interval statement exact",gB.result==="\n    ∀ j, a ≤ j → j < b → nextColumns x L j = 0");
  check("generic permits empty interval",!gB.prefix.includes("a < b")&&!gB.prefix.includes("a ≤ b"));
  check("new full result literal old result plus one component",aH===pH.replace(PN,AN)+"\n        ∧ "+I.strengthened_following);
  check("strengthening same selected type exact",I.strengthened_following===I.parent_following.slice(0,-1)+" ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0))");
  check("old following component present in parent",pH.includes(I.parent_following)&&PA.includes("have hFollowing : "+I.parent_following+" := by"));
  check("complete81st component occurs in proof",A.includes("have hFollowingZeros : "+I.strengthened_following+" := by"));
  const old=outer(PA),now=outer(A);
  check("outer80 kept literal with81st addition",old.length===80&&now.length===81&&eq(now.slice(0,80),old)&&now[80]==="hFollowingZeros");
  check("parent80 input description matches actual constructor",eq(I.parent_terms,old));
  const obtain=A.match(/  obtain ⟨([^]*?)⟩ :=\n    P196\./);
  check("full80 parent destructuring names",obtain&&eq(obtain[1].split(",").map(x=>x.trim()),old));
  check("one unchanged13-argument parent call",occ(A,PM+"."+PN+"\n      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3")===1);
  check("parent following retained before destructuring copy",A.includes("have hFollowingCopy := hFollowing\n  obtain ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,\n    hxy, hXZeros, hX14, hY18⟩ := hFollowingCopy"));
  check("same two witnesses and twelve old facts retained",A.includes("exact ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,\n      hxy, hXZeros, hX14, hY18, hXThree, hYZeros⟩"));
  check("separate growing existential x is unused",occ(A,"_xOther")===1&&occ(A,"_hrxOther")===1&&occ(A,"_hOtherX18")===1);
  check("no replacement canonical witness selection",!/(canonical_exists|canonical_predecessor|Classical\.choose|Nonempty\.some)/.test(A));
  check("both old branch clauses remain",occ(I.strengthened_following,"columnSum v V i = 14 →")===1&&occ(I.strengthened_following,"columnSum v V i = 18 →")===1);
  check("new zero clause is unconditional",I.strengthened_following.endsWith("(∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0))")&&!I.strengthened_following.includes("= 18 →\n          (∀ j"));
  check("original canonical times preserved",eq(API.canonical_times,{d:"k",r:"k+1",x:"k+2",y:"k+3"}));

  const F=I.sources["P196.Foundations.LychrelDigitSums"];
  check("accepted Foundation exact8a865",id(F).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("Admissible projection bound and symmetry",F.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))"));
  for(const n of ["carry_bounded","folded_carry_transition","folded_emission_no_overflow","folded_delay_update","folded_emission_overflow","canonical_admissible"])
    check("ordinary public Foundation supplier "+n,new RegExp("^theorem "+n+"\\b","m").test(F));
  check("physical reflected recurrence exact",F.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
  check("physical NG emission exact",F.includes("(q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"));
  check("physical growing delayed emission exact",F.includes("(q i + carry q i) % 10 + extended q L (L - i)"));
  check("physical delayed update exact",F.includes("extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10"));

  const gSpans=[
    ["left endpoint branch","by_cases hEq : j = a\n    · simpa only [hEq] using hBefore"],
    ["left interior branch","have hZero := hZeros (j-1) (by omega) (by omega)"],
    ["right endpoint branch","by_cases hEq : j+1 = b\n    · simpa only [hEq] using hAfter"],
    ["right interior branch","have hZero := hZeros (j+1) (by omega) (by omega)"],
    ["actual prior low carry bound","carry_bounded x L hx.2.2.1 (j-1) (by omega)"],
    ["prior low recurrence","(folded_carry_transition x L (j-1) (by omega) hx.2.2.2.1).1"],
    ["positive predecessor normalization","have hPreviousIndex : j-1+1 = j := by omega\n  rw [hPreviousIndex] at hPreviousCell"],
    ["low cut zero","have hLow : carry x j = 0 := by omega"],
    ["actual next reflected bound","carry_bounded x L hx.2.2.1 (L-1-(j+1)) (by omega)"],
    ["next reflected recurrence","(folded_carry_transition x L (j+1) (by omega) hx.2.2.2.1).2"],
    ["high cut zero","have hHigh : carry x (L-(j+1)) = 0 := by omega"],
    ["high index normalization","have hReflect : L-1-j = L-(j+1) := by omega"],
    ["nongrowing active output","folded_emission_no_overflow x L j hjL hx.2.2.2.1 hNG"],
    ["zero emission substitutions","rw [hZero, hLow, hReflect, hHigh] at hEmission\n  omega"]
  ];
  for(const [name,span]of gSpans)check("generic proof "+name,G.includes(span));
  const aSpans=[
    ["supplied canonical r","NormalizationBridge.canonical_admissible (orbit 196 (k+1)) r W hr"],
    ["actual low2 bound","carry_bounded (columnSum r W) W hrAdm.2.2.1 2 (by omega)"],
    ["normalized low3 recurrence","change carry (columnSum r W) 3 =\n    (columnSum r W 2+carry (columnSum r W) 2)/10 at hRLowThreeCell"],
    ["r2 before low3 deduction","rw [hr2] at hRLowThreeCell\n  have hRLowThree : carry (columnSum r W) 3 = 1 := by omega"],
    ["existing r3 nine","have hRThree : columnSum r W 3 = 9 := hRNines 3 (by omega) (by omega)"],
    ["physical delayed cell2","have hDelay := folded_delay_update (columnSum r W) W 2 (by omega)\n    hrAdm.2.2.2.1"],
    ["reflected index2 normalization","have hReflect : W-1-2 = W-3 := by omega"],
    ["supplied high3 before remainder","rw [hr2, hReflect, hrHigh3] at hDelay\n  change extended (columnSum r W) W (W-3) = (15+1)%10 at hDelay"],
    ["selected growing r-to-x output3","rw [hrx 3 (by omega), hRThree, hRLowThree, hDelaySix] at hEmission"],
    ["derived selected x3 six","have hXThree : columnSum x (W+1) 3 = 6 := by omega"],
    ["right boundary exhaustive retained disjunction","have hAfter : columnSum x (W+1) i ≤ 8 := by\n    rcases hCombined with hFourteen | hEighteen"],
    ["fourteen selected x boundary","have hZero := hX14 hFourteen.1\n      omega"],
    ["eighteen selected y equation and bound","have hYCopy := hY18 hEighteen.1\n      obtain ⟨_, _, _, _, hYValue, _, hYUpper, _⟩ := hYCopy"],
    ["eighteen small x inferred","have hXSmall : columnSum x (W+1) i ≤ 6 := by omega"],
    ["literal left neighbor","change columnSum x (W+1) 3 ≤ 8"],
    ["generic applies to identical x","nongrowing_zero_interval_of_small_boundaries\n      (columnSum x (W+1)) (W+1) 4 i hxAdm hxNG (by omega) (by omega)\n      hBefore hAfter hXZeros"],
    ["all selected x-to-y active columns","have hZero := hZeroOutputs j hj4 hji\n    rw [hxy j (by omega)] at hZero\n    exact hZero"]
  ];
  for(const [name,span]of aSpans)check("actual proof "+name,A.includes(span));
  check("generic threshold exact",8+1===9&&Math.floor(9/10)===0);
  check("r2 forces low3 and delayed6",Math.floor(15/10)===1&&Math.floor(16/10)===1&&16%10===6);
  check("r3 output exactly6",(9+1)%10+6===6);
  check("eighteen bound implication integer threshold",2*7>13&&2*6<=13&&6<=8);
  check("fourteen bound covers0",0<=8);
  check("manual interval obligations recorded without enumeration",P.manual_review.generic_interval.empty_interval==="vacuous"&&P.manual_review.generic_interval.singleton==="both boundary branches apply"&&P.operations.new_scalar_enumeration===false);

  check("eight original creations and eight revisions",J.creations.length===8&&J.revisions.length===8&&J.total_file_stage_count===16);
  const state={};let positions=0;
  for(const q of J.creations){
    check("creation full bytes "+q.key,q.before===""&&q.forward.remove===q.before&&q.forward.insert===q.after&&q.inverse.remove===q.after&&q.inverse.insert===q.before);
    identityRecord("creation final identity "+q.key,q.after,q.after_identity);
    state[q.key]=q.after;positions++;
  }
  for(const q of J.revisions){
    check("revision exact preimage and transform "+q.label,state[q.key]===q.before&&occ(q.before,q.find)===q.occurrences&&q.before.split(q.find).join(q.replace)===q.after);
    check("revision whole reverse "+q.label,q.forward.remove===q.before&&q.forward.insert===q.after&&q.inverse.remove===q.after&&q.inverse.insert===q.before);
    identityRecord("revision identity "+q.label,q.after,q.after_identity);
    state[q.key]=q.after;positions+=q.occurrences;
  }
  check("seventeen file positions",positions===17&&J.total_file_positions===17);
  for(const [k,s]of Object.entries(state))check("selected complete reconstruction "+k,s===f[k].content);
  for(const q of J.revisions.slice().reverse()){if(state[q.key]!==q.after)throw Error("reverse stage");state[q.key]=q.before;}
  for(const q of J.creations.slice().reverse()){if(state[q.key]!==q.after)throw Error("reverse creation");state[q.key]=q.before;}
  check("all complete inverses empty",Object.values(state).every(s=>s===""));
  let components=0;
  for(const c of J.components){let old=null;for(const q of c.stages){
    check("complete component correspondence "+q.label,(old===null||old===q.before)&&q.forward.remove===q.before&&q.forward.insert===q.after&&q.inverse.remove===q.after&&q.inverse.insert===q.before);
    identityRecord("component exact resulting bytes "+q.label,q.after,q.after_identity);old=q.after;components++;
  }}
  check("six header/tuple component stages",components===6&&J.component_stage_count===6);
  check("historical conditional source remains explicit",J.historical_conditional_creation_inverse==="1cde5e60c6626d3072d7f5cf231c3aa703f557dd"&&IDX.history.conditional_source==="95d32be5770f81a20cec1d5e658ad276ee063742");
  check("no generic change during strengthening",f.generic.git_blob===I.conditional_history.files.generic.git_blob);
  check("source-only status and no new authority",[API,T,C,J].every(x=>x.status==="SOURCE_ONLY_NATIVE_PENDING")&&T.runtime===null&&C.runtime===null&&J.runtime===null&&IDX.native===null&&IDX.runtime===null&&IDX.base===null);
  check("API historical pending author marker is qualified",API.verification.author_source_checks==="PENDING_AT_METADATA_CREATION"&&IDX.author.checks_passed===287);
  check("no whole-orbit or global-exclusion claim",API.scope_qualification.includes("not a global selector, occurrence or exclusion theorem"));
  check("review operations remain source only",P.operations.source_review===true&&Object.entries(P.operations).filter(([k])=>k!=="source_review").every(([,v])=>v===false));
  return {
    schema:"P196.Root179.UnconditionalFollowingZeroPrefix.IndependentPeerChecks.v1",
    status:"PASS_SOURCE_ONLY",checks:rows.length,failed_checks:0,
    scope:{new_modules:2,full_endpoints:2,explicit_arguments:[11,13],total_arguments:24,source_closure:26,unchanged_parent_sources:24,retained_outer_components:80,new_outer_components:81,same_following_terms:[14,16],creation_stages:8,revision_stages:8,file_positions:17,component_stages:6},
    corrections:[],author_reproduction:{checks:287,exact:true,execution_count_in_review:1},
    qualification:"Independent complete source/API/inverse/identity review. Mathematical deductions manually inspected; executable checks establish saved-source correspondence, not Lean elaboration or kernel acceptance. No new scalar census, archive, controller, provider, workflow or ref action.",
    results:rows
  };
}
