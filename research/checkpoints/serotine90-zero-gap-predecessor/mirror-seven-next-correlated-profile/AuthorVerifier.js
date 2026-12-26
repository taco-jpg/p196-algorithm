"use strict";
function verifyMirrorSevenNextCorrelated(I) {
  const U=Function(I.byte_utility.source+";return P196RawDataBytes;")();
  const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass,evidence=null)=>checks.push({name,pass:!!pass,evidence});
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const count=(s,t)=>s.split(t).length-1,compact=s=>s.replace(/\s+/g," ").trim();
  const F=I.files,API=JSON.parse(F["PublicAPI.json"]),T=JSON.parse(F["FullPublicTypes.json"]),
    C=JSON.parse(F["SourceClosure.json"]),J=JSON.parse(I.inverse_raw);
  const gn="ZeroGapMirrorSevenNextCorrelatedProfile.lean.txt",
    an="ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.lean.txt",
    G=F[gn],A=F[an],PG="P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
    PA="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine",
    CD="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    FOUNDATION=I.sources["P196.Foundations.LychrelDigitSums"];
  check("exact author input schema",I.schema==="p196-mirror-seven-next-correlated-author-input-v1");
  check("reviewed byte utility identity",id(I.byte_utility.source).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  check("eight complete selected files",Object.keys(F).length===8&&J.files.length===8);
  for(const [name,body]of Object.entries(F))check("whole selected identity "+name,eq(id(body),I.identities[name]),id(body));
  check("selected generic identity",id(G).computed_git_blob==="10102deab9f004a6190d347ad555435690cf748c");
  check("selected actual identity",id(A).computed_git_blob==="e9d4f613be377899f24cf0cb8601e6a83b0759f7");
  check("complete inverse identity",id(I.inverse_raw).computed_git_blob==="d53f42a0d9b47a493a8d829c1c54c062ccf78c87");
  for(const row of J.files) {
    const s=row.stages;
    check("complete creation forward "+row.path,row.before===""&&s.length===1&&s[0].operation==="whole_file_create"&&s[0].before===""&&s[0].after===F[row.path]&&row.after===F[row.path]&&eq(id(row.after),row.after_identity));
    check("complete creation inverse "+row.path,row.inverse.operation==="whole_file_remove_if_exact"&&row.inverse.before===F[row.path]&&row.inverse.after===""&&row.inverse.after===row.before);
  }
  let h=J.public_header_derivation.before;
  for(const [i,st]of J.public_header_derivation.stages.entries()){check("header stage"+i+" unique forward",count(h,st.before)===st.occurrences&&st.occurrences===1);h=h.replace(st.before,st.after);}
  check("two header stages reach exact current header",J.public_header_derivation.stages.length===2&&h===J.public_header_derivation.after);
  for(const [i,st]of [...J.public_header_derivation.stages].reverse().entries()){check("header reverse stage"+i+" unique",count(h,st.after)===st.occurrences);h=h.replace(st.after,st.before);}
  check("public header inverse recovers full original",h===J.public_header_derivation.before&&h===I.actual_old_header);
  function header(s,name){let a=s.indexOf("theorem "+name+"\n"),b=s.indexOf(" := by",a);if(a<0||b<0)throw Error("full theorem boundary");return s.slice(a,b);}
  function formals(h,name){
    let p=("theorem "+name).length,names=[],groups=[];
    while(p<h.length){while(/\s/.test(h[p]||""))p++;if(h[p]===":")return{names,groups,tail:h.slice(p+1)};if(h[p]!=="(")throw Error("unexpected caller boundary");
      let start=++p,d=1;while(p<h.length&&d){if(h[p]==="(")d++;if(h[p]===")")d--;p++;}if(d)throw Error("unclosed caller");
      const g=h.slice(start,p-1),k=g.indexOf(":");if(k<0)throw Error("untyped caller");groups.push(g);names.push(...g.slice(0,k).trim().split(/\s+/));}
    throw Error("missing result");
  }
  const GH=header(G,API.generic.theorem),AH=header(A,API.actual.theorem),
    GB=formals(GH,API.generic.theorem),AB=formals(AH,API.actual.theorem);
  const oldName="actual196_five_two_seven_nine_mirror_seven_next_non_nine";
  const PH=header(I.sources[PA],oldName),PB=formals(PH,oldName);
  check("generic complete24 caller",GB.names.length===24&&eq(GB.names,["v","q","p","d","r","V","W","i","hv","hq","hp","hd","hr","hvG","hqNG","hpNG","hdNG","hWidth","hvq","hqp","hpd","hdr","hProfile","hSeven"]));
  check("actual complete13 caller",AB.names.length===13&&eq(AB.names,["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"]));
  check("all actual caller groups retained literally",eq(AB.groups,PB.groups));
  check("entire80-component parent result retained literally",AH.replace("theorem "+API.actual.theorem,"theorem "+oldName)===PH+I.actual_appendix);
  check("no caller age or additional representative",API.actual.added_hypotheses.length===0&&API.actual.same_rows_and_witnesses===true&&AB.names.length===PB.names.length);
  check("generic five admissible rows",["hv : Admissible V v","hq : Admissible W q","hp : Admissible W p","hd : Admissible W d","hr : Admissible W r"].every(x=>GB.groups.includes(x)));
  check("generic four actual clock premises",["hvG : carry v V = 1","hqNG : carry q W = 0","hpNG : carry p W = 0","hdNG : carry d W = 0"].every(x=>GB.groups.includes(x)));
  check("generic four full physical joins",["hvq : ∀ j, j < W → nextColumns v V j = q j","hqp : ∀ j, j < W → nextColumns q W j = p j","hpd : ∀ j, j < W → nextColumns p W j = d j","hdr : ∀ j, j < W → nextColumns d W j = r j"].every(x=>GB.groups.includes(x)));
  check("original width and complete profile are inputs",GB.groups.includes("hWidth : V+1 = W")&&GB.groups.includes("hProfile : MirrorForwardDepartureProfile v q p d r V W i")&&GB.groups.includes("hSeven : v i = 7"));
  for(const [kind,source,h,b,auditName]of [["generic",G,GH,GB,"ImportedGenericAudit.lean.txt"],["actual",A,AH,AB,"ImportedActualAudit.lean.txt"]]){
    const e=API[kind],audit=F[auditName];
    check(kind+" exact full type and API",h===T.types[kind]&&h===API.full_types[kind]&&e.explicit_inputs===b.names.length);
    check(kind+" complete audit header once",count(audit,h.replace("theorem "+e.theorem,"example")+" := by")===1&&(audit.match(/^example\b/gm)||[]).length===1);
    check(kind+" all audit arguments in order",compact(audit).includes("exact "+e.theorem+" "+b.names.join(" ")));
    check(kind+" API source and audit identities",eq(e.source,id(source))&&eq(e.audit,id(audit)));
    check(kind+" exact public axiom-print names",count(source,"#print axioms "+e.theorem)===1&&count(audit,"#print axioms "+e.theorem)===1);
    check(kind+" fixed options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>count(source,"set_option "+x)===1));
    check(kind+" no proof bypass",!/\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b|^(?:axiom |opaque |unsafe |macro |syntax )/m.test(source));
    check(kind+" exact module namespace",count(source,"namespace "+e.module+"\n")===1&&source.includes("\nend "+e.module+"\n"));
  }
  check("full24 plus13 metadata",eq(T.full_arities,[24,13]));

  const definition=G.slice(G.indexOf("def MirrorSevenNextCorrelatedProfile"),G.indexOf("\ntheorem "));
  check("complete sole support definition exported literally",definition===API.support_definition&&definition===T.support_definition&&(G.match(/^def /gm)||[]).length===1);
  check("all four parameters are actual carry cuts",definition.includes("let γ := carry v (V-(i+1))\n  let η := carry q (W-(i+2))\n  let θ := carry p (W-(i+2))\n  let ε := carry d (W-(i+2))"));
  check("all four actual cuts bounded",definition.includes("γ ≤ 1 ∧ η ≤ 1 ∧ θ ≤ 1 ∧ ε ≤ 1 ∧"));
  check("next common low cuts0/1/1",definition.includes("carry q (i+2) = 0 ∧ carry p (i+2) = 1 ∧ carry d (i+2) = 1 ∧"));
  check("Q7 entire correlated branch",definition.includes("(v (i+1) = 0 ∧ q (i+1) = 7 ∧ p (i+1) = 16 ∧\n      d (i+1) = 14 ∧ r (i+1) = 9 ∧\n      γ = 0 ∧ η = 1 ∧ θ = 1 ∧ ε = 1)"));
  check("Q8 exact four row formulas",definition.includes("q (i+1) = 8 ∧ p (i+1) = 17+η ∧\n      d (i+1) = 15+2*η+θ ∧ r (i+1) = 10+4*η+2*θ+ε"));
  check("Q8 exact oldest coefficient and gamma correlation",definition.includes("(v (i+1) = 1 ∧ γ = 0) ∨ (v (i+1) = 10 ∧ γ = 1)"));
  check("generic retains original profile and non9",GB.tail.trim()==="MirrorForwardDepartureProfile v q p d r V W i ∧\n    d (i+1) ≠ 9 ∧ MirrorSevenNextCorrelatedProfile v q p d r V W i");
  const reuse="mirror_seven_forces_next_target_non_nine v q p d r V W i hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd hProfile hSeven";
  check("exact full20 parent theorem reused once",compact(G).includes(reuse)&&count(G,"mirror_seven_forces_next_target_non_nine")===1);
  check("old obstruction not reproved",G.includes("  obtain ⟨hOriginal, hNotNine⟩ :=")&&G.includes("  refine ⟨hOriginal, hNotNine, ?_⟩")&&!G.includes("intro hNextNine"));
  const tuples=s=>[...s.matchAll(/^  exact ⟨([^\n]+)⟩$/gm)].at(-1)?.[1].split(",").map(x=>x.trim());
  const oldTuple=tuples(I.sources[PA]),newTuple=tuples(A),obtain=(A.match(/  obtain ⟨([^\n]+)⟩ :=\n/)||[])[1]?.split(",").map(x=>x.trim());
  check("all80 parent obtained terms retained",oldTuple.length===80&&eq(obtain,oldTuple));
  check("complete81-term constructor",newTuple.length===81&&eq(newTuple,oldTuple.concat("hNextCorrelated")));
  check("constructor correspondence exact",eq(J.constructor_correspondence.before,oldTuple)&&eq(J.constructor_correspondence.after,newTuple)&&J.constructor_correspondence.retained_components===80&&J.constructor_correspondence.current_components===81);
  check("original11 witnesses retained",eq(API.actual.witnesses,["p","e","f","q","v","V","a","b","c","h","i"])&&API.actual.witnesses.every(x=>oldTuple.includes(x)));
  check("69 previous facts plus one new fact",API.actual.retained_facts===69&&API.actual.new_facts===70&&oldTuple.length-API.actual.witnesses.length===69&&newTuple.length-API.actual.witnesses.length===70);
  check("previous hMirrorSeven returned unchanged",oldTuple.at(-1)==="hMirrorSeven"&&newTuple[79]==="hMirrorSeven"&&newTuple.at(-1)==="hNextCorrelated");
  check("one exact actual parent full13 invocation",count(A,PA+"."+oldName)===1&&compact(A).includes(PA+"."+oldName+" k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3"));
  check("new actual statement is universal on existing rows",I.actual_appendix.includes("(∀ j : Nat,")&&I.actual_appendix.includes("MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)")&&!/\b∃\b/.test(I.actual_appendix));
  check("actual generic full24 application on SAME rows",compact(A).includes("exact (mirror_seven_next_correlated_profile (columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) (columnSum r W) V W j hvAdm hqAdm hpa hdAdm hrAdm hvG hqNG hpNG hdNG hVQ hvq hqp hpd hdr hForwardProfile hSeven).2.2"));
  const cb=I.canonical_transport,donor=I.sources[CD],dstart=donor.indexOf("  have hdAdm :="),dend=donor.indexOf("  have hdLow2 :");
  check("literal full canonical transport donor",cb.length===908&&cb===donor.slice(dstart,dend)&&count(A,cb)===1);
  check("canonical correspondence forward and inverse identical",J.canonical_transport_correspondence.before===cb&&J.canonical_transport_correspondence.after===cb&&J.canonical_transport_correspondence.literal===true);
  check("canonical API transport identity",API.canonical_transport.donor==="2a800f2dfb4351ba1818896e875a3693774a6ab4"&&API.canonical_transport.literal_body===cb&&eq(API.canonical_transport.identity,id(cb)));
  check("canonical supplied r SAME value equality",cb.includes("(hNextCan.2.2.2.trans hr.2.2.2.symm)")&&cb.includes("have hTime : step (orbit 196 k) = orbit 196 (k+1) := rfl"));
  check("full d to r join from both output positions",cb.includes("have hdr : ∀ j, j < W →")&&cb.includes("rw [hOutputEq j hj, hOutputEq (W-1-j) hMirror]"));
  check("actual dNG derives from actual outer5",cb.includes("NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)")&&AB.groups.includes("h0 : columnSum d W 0 = 5"));
  for(const supplier of API.canonical_transport.public_suppliers)
    check("exact public canonical supplier "+supplier.name,FOUNDATION.includes(supplier.header)&&!FOUNDATION.includes("private "+supplier.header));
  check("public output-bounded supplier exists",/^theorem output_bounded\b/m.test(FOUNDATION));
  check("old clock copied before decomposition",A.includes("  have hClockCopy := hclock\n  rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩")&&newTuple.includes("hclock"));
  check("no new canonical choice or ancestor",!/\bcanonical_exists\b|\bClassical\.choose\b|\bobtain ⟨.*canonical_exists/.test(A));
  check("no strict next-cut room premise",!G.includes("i+2 < V")&&!G.includes("i + 2 < V")&&API.boundary.no_added_strict_next_cut_room===true);
  check("oldest next coefficient uses inherited room",G.includes("have hVBound := hv.2.2.1 (i+1) hRoom")&&G.includes("folded_carry_transition v V (i+1) hRoom")&&!G.includes("hv.2.2.1 (i+2)"));
  check("later reflected oldest cut stays actual and bounded",G.includes("carry_bounded v V hv.2.2.1\n    (V-(i+2)) (Nat.sub_le V (i+2))"));
  check("no direct later oldest coefficient inspection",!G.includes("v (i+2) %")&&!G.includes("v (i+2) =")&&!G.includes("v (i+2) ≤"));
  check("literal four successor/reflection normalizations",[
    "have hNextIndex : (i+1)+1 = i+2 := by omega",
    "have hPreviousReflect : V-1-i = V-(i+1) := by omega",
    "have hVNextReflect : V-1-(i+1) = V-(i+2) := by omega",
    "have hNextReflect : W-1-(i+1) = W-(i+2) := by omega"].every(x=>G.includes(x)));

  const anchors=[
    ["growing delay normalized before interval use","change q (i+1) = v (i+1) % 10 + (7+carry v (V-(i+1))) at hEmission"],
    ["physical oldest reflected recurrence normalized","have hVHigh := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).2\n  rw [hVNextReflect] at hVHigh"],
    ["d next non9 imported fact enters lower10","have hDLowerNine : 9 ≤ d (i+1) := by omega\n  have hDLowerTen : 10 ≤ d (i+1) := by omega"],
    ["d zero low summand simplified","rw [hNextIndex, hDLowZero] at hDLow\n  simp only [Nat.add_zero] at hDLow"],
    ["next d low carry fixed by bounded digit","have hDLowNextOne : carry d (i+2) = 1 := by omega"],
    ["actual r reflected recurrence and lower9","have hRHigh := (folded_carry_transition r W (i+1) hjW hr.2.2.2.1).2\n  rw [hRHighOne, hNextReflect] at hRHigh\n  have hRLower : 9 ≤ r (i+1) := by omega"],
    ["complete fourth forward physical law used","have hDR := next_column_no_overflow d W (i+1) hjW hd.2.2.2.1 hdNG"],
    ["R plus20 normalized before D lower14","change r (i+1)+20 = 2*d (i+1)+carry d (W-(i+2)) at hDR\n  have hDLowerFourteen : 14 ≤ d (i+1) := by omega"],
    ["Q9 contradiction uses local copies of full recurrences","have hQNotNine : q (i+1) ≠ 9 := by\n    intro hQNine\n    have hQLocal := hQLow\n    have hQPLocal := hQP\n    rw [hQNine] at hQLocal hQPLocal"],
    ["Q9 p recurrence retained before contradiction","have hPLastOne : carry p (i+2) = 1 := by omega\n    have hPDLocal := hPD\n    rw [hPLastOne] at hPDLocal\n    omega"],
    ["common next q low0 and exact equation","have hQLowNextZero : carry q (i+2) = 0 := by omega\n  rw [hQLowNextZero] at hQP\n  change p (i+1) = 2*q (i+1)+1+carry q (W-(i+2)) at hQP"],
    ["common next p low1 and exact equation","have hPLowNextOne : carry p (i+2) = 1 := by omega\n  rw [hPLowNextOne] at hPD\n  change d (i+1)+20 = 2*p (i+1)+1+carry p (W-(i+2)) at hPD"],
    ["new profile receives actual bounds and common cuts","refine ⟨hGammaBound, hEtaBound, hThetaBound, hEpsilonBound,\n    hQLowNextZero, hPLowNextOne, hDLowNextOne, ?_⟩"],
    ["only forced Q7/Q8 split","by_cases hQSeven : q (i+1) = 7"],
    ["Q7 epsilon forced rather than assumed","have hEpsilonOne : carry d (W-(i+2)) = 1 := by omega"],
    ["Q7 oldest proof uses both emission and physical reflection","have hGammaZero : carry v (V-(i+1)) = 0 := by omega\n    have hVHighLocal := hVHigh\n    rw [hGammaZero] at hEmissionLocal hVHighLocal\n    have hVZero : v (i+1) = 0 := by omega"],
    ["Q7 exact full correlated constructor","exact ⟨hVZero, hQSeven, hPSixteen, hDFourteen, hRNine,\n      hGammaZero, hEtaOne, hThetaOne, hEpsilonOne⟩"],
    ["Q8 exact D formula","d (i+1) = 15+2*carry q (W-(i+2))+carry p (W-(i+2)) := by omega"],
    ["Q8 exact R formula","r (i+1) = 10+4*carry q (W-(i+2))+2*carry p (W-(i+2))+\n          carry d (W-(i+2)) := by omega"],
    ["Q8 splits actual gamma without extra oldest room","by_cases hGammaZero : carry v (V-(i+1)) = 0"],
    ["Q8 gamma0 both equations rewritten","rw [hGammaZero] at hEmissionLocal hVHighLocal\n        left\n        refine ⟨?_, hGammaZero⟩"],
    ["Q8 gamma1 both equations rewritten","rw [hGammaOne] at hEmissionLocal hVHighLocal\n        right\n        refine ⟨?_, hGammaOne⟩"],
    ["Q8 full correlated constructor","exact ⟨hQEight, hPValue, hDNextValue, hRNextValue, hOldestCases⟩"]
  ];
  for(const [name,x]of anchors)check(name,count(G,x)===1);
  for(const [row,hyp,name]of [["q","hq","hEtaBound"],["p","hp","hThetaBound"],["d","hd","hEpsilonBound"],["r","hr","hRNextBound"]])
    check("actual next reflected "+row+" cut bound",G.includes("have "+name+" := carry_bounded "+row+" W "+hyp+".2.2.1\n    (W-(i+2)) (Nat.sub_le W (i+2))"));
  for(const [row,hyp,name]of [["q","hq","hQLNextBound"],["p","hp","hPLNextBound"],["d","hd","hDLNextBound"]])
    check("actual next low "+row+" carry bound",G.includes("have "+name+" := carry_bounded "+row+" W "+hyp+".2.2.1 (i+2) (by omega)"));
  for(const n of ["carry_bounded","folded_delay_update","folded_emission_overflow","folded_carry_transition","next_column_no_overflow"])
    check("Foundation public law "+n,new RegExp("^theorem "+n+"\\b","m").test(FOUNDATION));
  const map=new Map(C.nodes.map(n=>[n.module,n]));
  check("complete25-node source inventory",map.size===25&&C.nodes.length===25&&Object.keys(I.sources).length===25&&API.closure_modules===25);
  const imports=s=>(s.match(/^import P196\.[^\s]+$/gm)||[]).map(x=>x.slice(7));
  for(const n of C.nodes){
    check("closure identity "+n.module,eq(id(I.sources[n.module]),n.source),n.source.computed_git_blob);
    check("exact project imports "+n.module,eq(imports(I.sources[n.module]),n.imports),n.imports);
  }
  check("generic sole direct parent",eq(imports(G),[PG]));
  check("actual exact two direct parents",eq(imports(A),[API.generic.module,PA]));
  const visited=new Set(),active=new Set();let acyclic=true,closed=true;
  function visit(m){if(active.has(m)){acyclic=false;return;}if(visited.has(m))return;const n=map.get(m);if(!n){closed=false;return;}active.add(m);for(const d of n.imports)visit(d);active.delete(m);visited.add(m);}
  visit(API.generic.module);visit(API.actual.module);
  check("entire25 closure reachable and acyclic",closed&&acyclic&&visited.size===25);
  const order=new Map(C.nodes.map((n,i)=>[n.module,i]));
  check("all dependencies precede dependents",C.nodes.every(n=>n.imports.every(d=>order.get(d)<order.get(n.module))));
  check("effective679 incoming source remains selected",map.get("P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile").source.computed_git_blob==="679145c7099c9b240474804fc64104377522ada9");
  check("accepted Foundation identity remains exact",map.get("P196.Foundations.LychrelDigitSums").source.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("reviewed mirror7 generic identity",map.get(PG).source.computed_git_blob==="ba24e15d988e2222866c565ea7793ad3ce259420");
  check("reviewed mirror7 actual identity",map.get(PA).source.computed_git_blob==="e949074bf0695e95b6683608d690fe76c57c7708");
  check("exact parent independent155 index",id(I.parent_peer.raw_index).computed_git_blob==="1b6a942e6f35de5f65935f36f63173c2d8325b9f"&&API.actual.parent_peer===I.parent_peer.index);
  const sum=(a,b)=>a.map((x,i)=>x+b[i]),mul=(k,a)=>a.map(x=>k*x);
  const one=[1,0,0,0],twenty=[20,0,0,0],theta=[0,0,1,0],epsilon=[0,0,0,1];
  const P7=[15,1,0,0],P8=[17,1,0,0],D7=sum(sum(mul(2,P7),sum(one,theta)),mul(-1,twenty)),
    D8=sum(sum(mul(2,P8),sum(one,theta)),mul(-1,twenty)),
    R7=sum(sum(mul(2,D7),epsilon),mul(-1,twenty)),R8=sum(sum(mul(2,D8),epsilon),mul(-1,twenty));
  const certificate={
    representation:"affine coefficients [constant,eta,theta,epsilon]; no tuple enumeration",
    branch7:{P:P7,D:D7,R:R7,saturated_values:[P7.reduce((a,b)=>a+b),D7.reduce((a,b)=>a+b),R7.reduce((a,b)=>a+b)]},
    branch8:{P:P8,D:D8,R:R8},
    D_lower_from_R:Math.ceil((9+20-1)/2),
    Q9:{P_min:2*9+1-10,P_max:2*9+1+1-10,D_max:2*(2*9+1+1-10)+1+1-20},
    oldest_Q7_gamma0:{lower_multiple:Math.ceil(0/10)*10,upper_multiple:Math.floor(9/10)*10},
    oldest_Q8_gamma0:{remainder:1,upper:9},
    oldest_Q8_gamma1:{lower:9,upper:18,lower_multiple:Math.ceil(9/10)*10,upper_multiple:Math.floor(18/10)*10}
  };
  check("symbolic D lower14",certificate.D_lower_from_R===14);
  check("Q9 contradiction interval",certificate.Q9.P_min===9&&certificate.Q9.P_max===10&&certificate.Q9.D_max===2&&certificate.Q9.D_max<14);
  check("Q7 symbolic D formula",eq(D7,[11,2,1,0]));
  check("Q7 symbolic R formula",eq(R7,[2,4,2,1]));
  check("Q7 positive weights force all three bits at maximum",R7.slice(1).every(x=>x>0)&&R7.reduce((a,b)=>a+b)===9);
  check("Q7 saturated rows are16/14/9",eq(certificate.branch7.saturated_values,[16,14,9]));
  check("Q8 symbolic P formula",eq(P8,[17,1,0,0]));
  check("Q8 symbolic D formula",eq(D8,[15,2,1,0]));
  check("Q8 symbolic R formula",eq(R8,[10,4,2,1]));
  check("common q next low0 interval",Math.floor((7+1)/10)===0&&Math.floor((8+1)/10)===0);
  check("common p next low1 interval",Math.floor((15+1)/10)===1&&Math.floor((18+1)/10)===1);
  check("common d next low1 interval",Math.floor(10/10)===1&&Math.floor(18/10)===1);
  check("Q7 gamma0 remainder0 fixes oldest0",certificate.oldest_Q7_gamma0.lower_multiple===0&&certificate.oldest_Q7_gamma0.upper_multiple===0);
  check("Q8 gamma0 remainder1 below10 fixes oldest1",certificate.oldest_Q8_gamma0.remainder===1&&certificate.oldest_Q8_gamma0.upper<10);
  check("Q8 gamma1 remainder0 in9..18 fixes oldest10",certificate.oldest_Q8_gamma1.lower_multiple===10&&certificate.oldest_Q8_gamma1.upper_multiple===10);
  check("scope metadata37 explicit inputs",eq(C.scope.full_arities,[24,13])&&C.scope.explicit_arguments===37);
  check("source-only runtime/base remain NULL",API.status==="SOURCE_ONLY_NATIVE_PENDING"&&API.native===null&&API.base===null&&API.new_provider_acquisitions===0);
  check("no prohibited author actions",Object.values(I.operations).every(v=>v===false));
  check("bounded held-source scan accurately scoped",I.held_supplier_scan.source_count===23&&I.held_supplier_scan.scope.includes("no repository-wide absence claim"));
  check("no independent source-peer claim",I.authorship.independent_source_peer===null&&F["Notes.md"].includes("not a full independent source review"));
  check("notes preserve terminal-cut qualification",F["Notes.md"].includes("No premise i+2<V is added")&&F["Notes.md"].includes("vNext10"));
  const failed=checks.filter(x=>!x.pass);
  return{schema:"p196-mirror-seven-next-correlated-author-checks-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",checks_total:checks.length,passed:checks.length-failed.length,failed:failed.length,scope:{sources:2,full_arities:[24,13],explicit_arguments:37,source_closure:25,complete_creation_pairs:8,public_header_stages:2,retained_components:80,current_components:81},operations:I.operations,qualification:"Pure-JS byte, source, complete inverse, full interface, graph and fixed symbolic-interval checks. No Lean elaboration, scalar census, original provider, host or native execution.",symbolic_certificate:certificate,checks};
}
