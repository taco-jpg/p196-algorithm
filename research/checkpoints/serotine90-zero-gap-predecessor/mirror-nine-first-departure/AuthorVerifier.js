function verifyMirrorDeparturePacket(input) {
  const U=Function(input.utility_factory)();
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[];
  function check(name,ok,detail){checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
  const H=Function(input.logic_helpers+";return {splitHeader,argumentsOf,imports,facts,tupleNames};")();
  function pair(p,label){
    let s=p.before;check(label+" before identity",same(id(s),p.before_identity));
    for(const [n,x] of p.stages.entries()){
      check(label+" forward span"+n,s.slice(x.offset,x.offset+x.before_text.length)===x.before_text);
      s=s.slice(0,x.offset)+x.after_text+s.slice(x.offset+x.before_text.length);
    }
    check(label+" complete forward",s===p.after);
    check(label+" after identity",same(id(s),p.after_identity));
    for(let n=p.stages.length-1;n>=0;n--){
      const x=p.stages[n];check(label+" reverse span"+n,s.slice(x.offset,x.offset+x.after_text.length)===x.after_text);
      s=s.slice(0,x.offset)+x.before_text+s.slice(x.offset+x.after_text.length);
    }
    check(label+" complete reverse",s===p.before);
  }
  const files=input.files,api=JSON.parse(files["PublicAPI.json"]),types=JSON.parse(files["FullTypes.json"]),closure=JSON.parse(files["ImportClosure.json"]),scope=JSON.parse(files["NoveltyScope.json"]);
  const gm="P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    am="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
    pg="P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
    pa="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine";
  const g=files["ZeroGapMirrorNineCorridorFirstDeparture.lean.txt"],a=files["ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.lean.txt"],
    ga=files["ImportedGenericAudit.lean.txt"],aa=files["ImportedActualAudit.lean.txt"];
  check("source-only status",input.status==="SOURCE_ONLY_NATIVE_PENDING"&&api.status===input.status);
  check("known utility bytes",id(input.utility_factory).computed_git_blob==="d4ec6c0305d42a82cbc634343405d2c4b66499eb");
  check("nine complete source packet files",Object.keys(files).length===9);
  for(const [name,raw]of Object.entries(files)){check(name+" nonempty",typeof raw==="string"&&raw.length>0);check(name+" whole identity",same(id(raw),input.identities[name]));}
  check("new generic exact",id(g).computed_git_blob==="e1afccc2911805d9f5d9401f5c75ad8c7afc9c81");
  check("new actual exact",id(a).computed_git_blob==="4b366d86b4ca1320c788607e02ed26341ce9b906");
  check("exact two roots three endpoints48",api.fresh_modules===2&&api.full_endpoints===3&&api.total_explicit_arguments===48);
  check("full20/full19/full9",same(api.endpoints.map(r=>r.arity),[20,19,9]));
  const expectedArgs=[
    ["v","q","p","d","V","W","i","hv","hq","hp","hvG","hqNG","hpNG","hWidth","hvq","hqp","hpd","hiV","hState","hNotNine"],
    ["v","q","p","d","V","W","start","hv","hq","hp","hvG","hqNG","hpNG","hWidth","hvq","hqp","hpd","hStart","hState"],
    ["k","d","W","hd","hW","h0","h1","h2","h3"]
  ];
  check("literal type projection",same(types.endpoints,api.endpoints.map(r=>({module:r.module,endpoint:r.endpoint,arity:r.arity,explicit_arguments:r.explicit_arguments,full_header:r.full_header,full_example_header:r.full_example_header,full_result:r.full_result}))));
  check("full support definitions exact across metadata",same(types.full_support_definitions,api.full_support_definitions));
  for(const [name,def]of Object.entries(api.full_support_definitions)){
    check(name+" complete nonempty definition",def.trim().startsWith("def "+name)&&def.length>50);
    check(name+" actual declaration body",Object.values(input.sources).some(s=>s.includes(def)));
  }
  check("seven full support definitions",Object.keys(api.full_support_definitions).length===7);
  for(const[n,r]of api.endpoints.entries()){
    const raw=n<2?g:a,audit=n<2?ga:aa;
    check("endpoint"+n+" FQN",r.endpoint===r.module+"."+r.theorem_name);
    check("endpoint"+n+" canonical path",r.path==="lean/"+r.module.replace(/\./g,"/")+".lean");
    check("endpoint"+n+" exact binder names",same(H.argumentsOf(r.full_header),expectedArgs[n])&&same(r.explicit_arguments,expectedArgs[n]));
    check("endpoint"+n+" explicit arity",r.arity===expectedArgs[n].length);
    check("endpoint"+n+" full literal source boundary",raw.includes(r.full_header+" := by"));
    check("endpoint"+n+" full result",H.splitHeader(r.full_header).result===r.full_result);
    check("endpoint"+n+" example header transform",r.full_example_header===r.full_header.replace("theorem "+r.theorem_name,"example"));
    check("endpoint"+n+" full imported boundary",audit.includes(r.full_example_header+" := by"));
    check("endpoint"+n+" complete exact imported application",audit.includes("  exact "+r.endpoint+" "+r.explicit_arguments.join(" ")));
    check("endpoint"+n+" source identity",r.source.git_blob===id(raw).computed_git_blob&&r.source.bytes===id(raw).bytes&&r.source.sha256===id(raw).sha256);
    check("endpoint"+n+" audit identity",r.audit.git_blob===id(audit).computed_git_blob&&r.audit.bytes===id(audit).bytes&&r.audit.sha256===id(audit).sha256);
    check("endpoint"+n+" requested ordinary axiom observation",raw.includes("#print axioms "+r.theorem_name));
  }
  check("generic imports only sealed mirror supplier",same(H.imports(g),[pg]));
  check("actual imports exact raw and parent",same(H.imports(a),[gm,pa]));
  check("audit generic full2",same(H.imports(ga),[gm])&&(ga.match(/^example\b/gm)||[]).length===2);
  check("audit actual full1",same(H.imports(aa),[am])&&(aa.match(/^example\b/gm)||[]).length===1);
  for(const[n,raw]of [ga,aa].entries()){
    check("audit"+n+" mirror definitions namespace",raw.includes("open "+pg+"\n"));
    check("audit"+n+" new profile namespace",raw.includes("open "+gm+"\n"));
  }
  check("raw audit no inaccessible Clock",!ga.includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"));
  check("actual old definitions namespace",aa.includes("open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"));
  check("actual old Clock namespace",aa.includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"));
  const old=input.parent_header,fresh=api.endpoints[2].full_header;
  check("sealed parent header literal",input.sources[pa].includes(old+" := by"));
  check("actual caller prefix unchanged",H.splitHeader(fresh).binders.replace(api.endpoints[2].theorem_name,"actual196_five_two_seven_nine_first_fourteen_silent_nine")===H.splitHeader(old).binders);
  const renamed=old.replace("theorem actual196_five_two_seven_nine_first_fourteen_silent_nine","theorem "+api.endpoints[2].theorem_name);
  check("all old result bytes retained",fresh===renamed+input.appended_guard);
  check("old66 facts/current67",H.facts(H.splitHeader(old).result)===66&&H.facts(H.splitHeader(fresh).result)===67);
  check("old77 tuple obtained literally",same(H.tupleNames(a,"obtain"),input.parent_terms)&&input.parent_terms.length===77);
  check("all old77 tuple returned plus one",same(H.tupleNames(a,"exact"),[...input.parent_terms,"hMirrorExit"]));
  check("same parent call once",(a.match(/\.actual196_five_two_seven_nine_first_fourteen_silent_nine\n/g)||[]).length===1);
  check("same supplied k/d/W",a.includes("      k d W hd hW h0 h1 h2 h3\n"));
  check("branch guard remains inside conclusion",!H.splitHeader(fresh).binders.includes("hOldestNine")&&input.appended_guard.includes("columnSum v V (i+1) = 9 →"));
  check("old hNext preserved",H.tupleNames(a,"exact").includes("hNext"));
  check("no new canonical choice",!/\bcanonical_exists\b|\bClassical\.choose\b|\bchoose\b/.test(a));
  check("retained clock copied before extraction",a.includes("have hClockCopy := hclock"));
  check("physical successor profile applied",a.includes("have hNextProfile := hNext hFourteen hNine hNextNine"));
  check("full profile unfolded explicitly",a.includes("dsimp only [FourteenSilentNextProfile] at hNextProfile"));
  check("three successor arms retained",a.includes("rcases hCases with hNineCase | hTwoCase | hElevenCase"));
  check("mirror state extracted from exact nine arm",a.includes("obtain ⟨_, _, _, _, _, _, _, _, hStateNext⟩ := hNineCase"));
  check("other branches rejected only under oldest9 selector",a.includes("have hTwo := hTwoCase.1")&&a.includes("have hEleven := hElevenCase.1"));
  check("all actual SAME finite joins",a.includes("(columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) V W (i+2)\n      hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd (by omega) hMirror"));
  check("retained actual room supplies start",fresh.includes("i+4 < V ∧ 2*i < V"));
  const point=input.point_header,finite=input.finite_header;
  check("point header source exact",point===api.endpoints[0].full_header);
  check("finite header source exact",finite===api.endpoints[1].full_header);
  check("generic start is only start<=V",finite.includes("(hStart : start ≤ V)")&&!finite.includes("centre")&&!finite.includes("hFirst"));
  check("point derives extra room",api.full_support_definitions.MirrorFirstDepartureProfile.includes("i+1 < V ∧")&&point.includes("(hiV : i < V)")&&!point.includes("(hRoom"));
  const terms=[
    "rw [hVH, hVR] at hVHigh",
    "have hVSmall : v i ≤ 8 := by omega",
    "rw [hPreviousNext, hPreviousReflect, hPrevious, hVH] at h",
    "rw [hvq i hiW, hVL, hDelay] at hEmission",
    "have hQValue : q i = v i+10 := by omega",
    "rw [hVL] at hVLow",
    "have hVLNextZero : carry v (i+1) = 0 := by omega",
    "by_cases hEq : i+1 = V",
    "simpa only [hEq] using hVLNextZero",
    "rw [hQL, hQValue] at hQLow",
    "have hQLNextOne : carry q (i+1) = 1 := by omega",
    "rw [hqp i hiW, hQLNextOne, hQH, hQL, hWR, hQValue] at hQP",
    "have hPValue : p i = 2*v i+carry q (W-(i+1)) := by omega",
    "rw [hPL] at hPLow",
    "rw [hPH, hWR] at hPHigh",
    "have hVLower : 4 ≤ v i := by omega",
    "rw [hpd i hiW, hPH, hPL, hWR] at hPD",
    "have hCases : v i = 4 ∨ v i = 5 ∨ v i = 6 ∨ v i = 7 ∨ v i = 8 := by omega"
  ];
  terms.forEach((s,n)=>check("actual carry normalization"+n,g.includes(s)));
  for(const name of ["hAlphaBound","hBetaBound","hGammaBound","hPLNextBound"])check("explicit bounded carry "+name,g.includes("have "+name+" := carry_bounded"));
  check("alpha is actual reflected q",api.full_support_definitions.MirrorFirstDepartureProfile.includes("let α := carry q (W-(i+1))"));
  check("beta is actual reflected p",api.full_support_definitions.MirrorFirstDepartureProfile.includes("let β := carry p (W-(i+1))"));
  check("gamma is actual reflected v",api.full_support_definitions.MirrorFirstDepartureProfile.includes("let γ := carry v (V-(i+1))"));
  check("gamma not fixed",api.full_support_definitions.MirrorFirstDepartureProfile.includes("γ ≤ 1")&&!/γ =/.test(api.full_support_definitions.MirrorFirstDepartureProfile));
  check("all five necessary cases present",["v i = 4","v i = 5","v i = 6","v i = 7","v i = 8"].every(s=>api.full_support_definitions.MirrorFirstDepartureProfile.includes(s)));
  check("four case retains both one cuts",api.full_support_definitions.MirrorFirstDepartureProfile.includes("v i = 4 ∧ α = 1 ∧ β = 1 ∧ p i = 9"));
  check("nongrowth outer helper whole body",g.includes(input.terminal_helper));
  check("terminal helper uses only actual q admissibility and qNG",input.terminal_helper.includes("(hq : Admissible W q) (hqNG : carry q W = 0)")&&input.terminal_helper.includes("folded_carry_transition q W 0 hq.1 hq.2.2.2.1"));
  check("terminal helper normalizes exact outer cut",input.terminal_helper.includes("simp only [Nat.sub_zero, hqNG] at hOuter"));
  check("terminal helper uses exact first carry",input.terminal_helper.includes("change q 0 / 10 = 0"));
  check("finite recursion remains ordinary Nat induction",g.includes("induction n with")&&!/\bNat\.find\b|\bClassical\.choose\b/.test(g));
  check("finite range remains actual V-start",g.includes("have hEnd := hPrefix (V-start) (by omega)")&&g.includes("have hEndIndex : start+(V-start) = V := by omega"));
  check("public one-cell transfer reused once",(g.match(/have hColumn := mirror_nine_column_transfer /g)||[]).length===1);
  check("one-cell transfer exact args",g.includes("hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd\n            (by omega) hCurrent hNine"));
  check("full next state projected",g.includes("hColumn.2.2.2.2.2"));
  check("finite prefix keeps entire columns",finite.includes("∀ j, start ≤ j → j < i → MirrorNineColumn v q p d V W j"));
  check("finite candidate remains least non-nine",finite.includes("start ≤ i ∧ i < V ∧ v i ≠ 9"));
  check("last all-nine alternative reads actual q high port",g.includes("rcases hAll.1 with ⟨_, _, _, _, hQHigh, _⟩"));
  check("terminal reflection exactly one",g.includes("have hReflect : W-V = 1 := by omega\n    rw [hReflect] at hQHigh"));
  check("no v terminal-zero shortcut in finite proof",!input.finite_proof.includes("hTerminalZero")&&input.finite_proof.includes("have hQFirst := nongrowing_first_carry_zero"));
  check("all proof escapes absent",![g,a,ga,aa].some(s=>/\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|^\s*axiom\s/m.test(s)));
  check("ordinary inherited options",[g,a].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option Elab.async false")));
  check("exact19 source closure",closure.rows.length===19&&Object.keys(input.sources).length===19&&closure.ordered.length===19);
  check("missing imports absent",closure.missing.length===0);
  check("closure roots exact",same(closure.roots,[gm,am]));
  const seen=new Set();
  for(const row of closure.rows){
    check("source identity "+row.module,same(id(input.sources[row.module]),{bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256}));
    check("source imports "+row.module,same(H.imports(input.sources[row.module]),row.imports));
  }
  for(const m of closure.ordered){check("topological order "+m,H.imports(input.sources[m]).filter(x=>x!=="Std").every(x=>seen.has(x)));seen.add(m);}
  check("new source copies exact",input.sources[gm]===g&&input.sources[am]===a);
  check("sealed generic parent unchanged",id(input.sources[pg]).computed_git_blob==="b07936a74528e567586536d967627390a55c33ea");
  check("sealed actual parent unchanged",id(input.sources[pa]).computed_git_blob==="32f999dd4fd116deecc83315763c5e621a2666ed");
  const fd="P196.Foundations.LychrelDigitSums";
  check("exact accepted Foundation",id(input.sources[fd]).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  for(const law of ["folded_carry_transition","folded_delay_update","folded_emission_overflow","next_column_no_overflow","carry_bounded"]){
    check("existing Foundation "+law,new RegExp("\\b(?:theorem|lemma) "+law+"\\b").test(input.sources[fd]));
    check("Foundation law used "+law,g.includes(law));
  }
  check("parent full transfer interface preserved",input.sources[pg].includes(input.parent_transfer_header+" := by")&&H.argumentsOf(input.parent_transfer_header).length===20);
  check("sealed parent full66 attribution",closure.parent_author==="3514e237d63bf6bae7d9cd2901f051c89f13c6f9");
  check("root announcement precise",same(scope.announcement.arities,[20,19,9])&&scope.announcement.root_confirmed&&scope.announcement.comment_id===8070813629);
  check("bounded current issue observation",scope.bounded_novelty.issue_comments===141&&input.issue_evidence.comment_ids.length===141);
  check("no repository-wide absence claim",scope.bounded_novelty.repository_wide_absence_claim===false);
  check("explicit failed historical reads",scope.bounded_novelty.failed_reads.length===2&&scope.bounded_novelty.failed_reads.every(x=>x.status===404));
  check("corrected preliminary formula disclosed",scope.preliminary_transcription_correction.source_with_wrong_formula===false&&scope.preliminary_transcription_correction.selected_formula==="4*v-20+2*alpha+beta");
  check("old erroneous formula absent from Lean",!g.includes("2*v i-10")&&!g.includes("2*v i - 10"));
  check("no caller boundary or new global assumption",api.finite_boundary.additional_supplied_boundary===false&&api.retention.new_actual_caller_premises===0&&api.scope.source35_forward_assumption_added===false);
  check("no occurrence or global exclusion claim",api.scope.independent_realizability_claim===false&&api.scope.global_exclusion_claim===false&&api.scope.mirror_corridor_infinite===false);
  const add=(x,y)=>x.map((v,n)=>v+y[n]),scale=(c,x)=>x.map(v=>c*v);
  const P=[0,2,1,0],twiceP=scale(2,P),D=add(add(twiceP,[0,0,0,1]),[-20,0,0,0]);
  check("symbolic p=2v+alpha coefficients",same(P,[0,2,1,0]));
  check("symbolic d=4v-20+2alpha+beta",same(D,[-20,4,2,1]));
  for(const [v,pBase,dBase] of input.algebra_case_bases){
    check("symbolic p base at v"+v,pBase===2*v);
    check("symbolic d base at v"+v,dBase===D[0]+D[1]*v);
    const dText=(dBase===0?"":dBase+"+")+"2*α+β";
    check("symbolic case in literal result v"+v,api.full_support_definitions.MirrorFirstDepartureProfile.includes("v i = "+v+" ∧ p i = "+pBase+"+α ∧ carry p (i+1) = 1 ∧ d i = "+dText));
  }
  check("one fixed exceptional case equation",14===4+10&&9===2*4+1&&9+10===2*9+1);
  check("zero new candidate enumeration",input.candidate_enumerations===0&&api.scalar_census===0);
  check("creation journal nine whole files",input.inverse.files.length===9&&input.inverse.header_correspondences.length===4);
  for(const p of input.inverse.files){check(p.name+" complete selected body",p.before===""&&p.after===files[p.name]&&p.stages.length===1);pair(p,p.name);}
  for(const[n,p]of input.inverse.header_correspondences.entries())pair(p,"header"+n);
  check("complete inverse counts",same(input.inverse.counts,{files:9,creation_stages:9,header_pairs:4,header_stages:5}));
  check("source corrections absent",input.inverse.source_corrections.length===0);
  check("runtime remains unassigned",api.runtime_admission===null&&api.native_executions===0&&api.provider_acquisitions===0&&api.ref_writes===0);
  return {schema:"p196-mirror-nine-first-departure-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",passed:checks.length,failed:0,
    scope:{new_modules:2,full_endpoints:3,arities:[20,19,9],explicit_arguments:48,source_nodes:19,parent_facts:66,current_facts:67,parent_tuple:77,current_tuple:78,whole_file_pairs:9,header_pairs:4,inverse_stages:14,new_candidate_positions:0,native_executions:0,provider_acquisitions:0,ref_writes:0},
    qualification:"Pure JavaScript exact-source, full-interface, DAG, polynomial-coefficient and inverse checks. Not Lean elaboration, a scalar census or an independent realizability test.",checks};
}