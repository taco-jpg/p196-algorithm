function checkActual196010436(I,U){
  const checks=[];
  const add=(name,pass,details)=>checks.push({name,pass:!!pass,details});
  const B=I.bodies,S=B.source.body,A=B.audit.body,C=JSON.parse(B.construction.body);
  const compact=s=>s.replace(/\s+/g," ").trim();
  const H=I.public_header;
  const src="9d17f4f5455e569c3b58104a0873880430ea8b42", aud="354a9c9b75e788b25857a0bd7e29cfeb354b4495";
  add("Exact selected pair and twenty whole direct bodies",
    Object.keys(B).length===20 &&
    Object.values(B).every(w=>{
      const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
      return r.computed_git_blob===w.record.computed_git_blob &&
        r.sha256===w.record.sha256 && r.bytes===w.record.bytes;
    }) && B.source.record.computed_git_blob===src && B.audit.record.computed_git_blob===aud,
    {source:src,audit:aud,bodies:Object.keys(B).length});
  const start=S.indexOf("theorem actual196010_second_profiles\n");
  const stop=S.indexOf(" := by",start);
  const header=S.slice(start+"theorem actual196010_second_profiles".length,stop);
  add("Complete full14 supplied-row interface and imported audit",
    H.full_arguments===14 &&
    H.args.join(" ")==="T L W p g hT hp hg hL hu0 hcU hcV hcR hG" &&
    header===H.header &&
    A.includes("example"+header+" :=\n  actual196010_second_profiles "+H.args.join(" ")+"\n") &&
    (A.match(/^example\b/gm)||[]).length===1 &&
    A.includes("#print axioms P196.Direct196Nongrowth.Earlier010Actual196.actual196010_second_profiles") &&
    header.includes("(hT : 6 ≤ T)") && header.includes("(hL : 2 ≤ L)") &&
    !/\(hMap\b|\(hWidth\b|\bExists\b|∃/.test(header),
    {fullArguments:14,entireLetResult:true,assumedMap:false,publicExistential:false});
  const R=B.raw_source.body;
  const rs=R.indexOf("theorem physical010_second_profiles\n");
  const re=R.indexOf(" := by",rs);
  const rawHeader=R.slice(rs,re);
  const rawPayload=rawHeader.slice(rawHeader.indexOf("    v 0 = 14")).trim()
    .replaceAll("(g 0)","(columnSum g W 0)")
    .replaceAll("(g 1)","(columnSum g W 1)");
  add("Entire raw010 result retained as one SAME-G conjunct",
    compact(header).includes(compact("("+rawPayload+") ∧")) &&
    S.includes("have hPhysical := physical010_second_profiles u L hu hL hu0 hcU hcV hcR hRaw") &&
    S.includes("rw [hMap 0 hZeroW, hMap 1 hOneW] at hPhysical") &&
    S.includes("refine ⟨hWidth.symm, ?_, hPhysical, hMiddle, hTen, hEleven, hNine⟩"),
    {rawSource:B.raw_source.record.computed_git_blob,rawFullArguments:9,retainedConjunct:true});
  const CT=C.template;
  add("Literal clock and canonical transport reuse with exact010 width adapter",
    CT.time_adapter.after.header===CT.time_adapter.before.header.replaceAll("earlier001_clock","earlier010_clock") &&
    CT.time_adapter.after.proof===CT.time_adapter.before.proof &&
    CT.iterated_width_adapter.after.proof===CT.iterated_width_adapter.before.proof &&
    CT.canonical_span.after===CT.canonical_span.before.replaceAll("earlier001_clock","earlier010_clock") &&
    S.includes("(hcV : carry (nextColumns u L) L = 1)") &&
    S.includes("(hcR : carry (nextColumns (nextColumns u L) L) (L + 1) = 0)") &&
    S.includes("nextColumns (nextColumns (nextColumns u L) L) (L + 1)) := by"),
    {template:B.template_source.record.computed_git_blob,newCoefficientScalarProofs:0,clockLower:6,sourceWidthLower:2});
  const N=compact(S);
  const common="(u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1) (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1))";
  add("All four raw projections and exact actual carry-port joins",
    N.includes("middle_profile "+common+" hP") &&
    N.includes("ten_profile "+common+" hP hTenHead") &&
    N.includes("eleven_profile "+common+" hP hElevenHead") &&
    N.includes("ten_nine_profile "+common+" hP hTenHead hNineSecond") &&
    S.includes("hv2.trans hc, hvBack.trans hh, hr2.trans hd") &&
    header.includes("carry v 2 = 1 ∧ carry v (L - 1) = 0 ∧ carry r 2 = 0") &&
    header.includes("(4 ≤ r 1 ∧ r 1 ≤ 14 ∧"),
    {projectionFullArguments:[9,10,10,11],allFreePortsRetained:true});
  const apiF=B.foundation.body,apiP=B.prefix_obstruction.body;
  add("Canonical APIs, width orientation and full active-map direction",
    apiF.includes("theorem iterPairs_representation (n : Nat) (d q : Nat → Nat) (L k : Nat)") &&
    apiF.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)") &&
    apiP.includes("theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)") &&
    N.includes("iterPairs_representation (orbit 196 (T - 6)) p u L 3 hp (fun _ _ => rfl)") &&
    N.includes("canonical_columns_agree (orbit 196 (T - 3)) d g (L + 1) W hd hg") &&
    S.includes("exact (hm i hiL).symm.trans (hSame i hiL)") &&
    header.includes("(∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i)") &&
    S.includes("rw [← hWidth]") &&
    S.startsWith("import P196.Direct196Nongrowth.Earlier010SecondColumn\nimport P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n"),
    {foundation:B.foundation.record.computed_git_blob,prefix:B.prefix_obstruction.record.computed_git_blob,mapDomain:"all i<W",nativeReplay:false});
  let inverse=true;
  const bodies=new Set();
  for(const pair of C.creation_pairs){
    bodies.add(pair.before);bodies.add(pair.after);
    let f=pair.before;
    for(const e of [...pair.edits].sort((a,b)=>b.at-a.at)){
      if(f.slice(e.at,e.at+e.before.length)!==e.before)inverse=false;
      f=f.slice(0,e.at)+e.after+f.slice(e.at+e.before.length);
    }
    if(f!==pair.after)inverse=false;
    let b=pair.after;
    for(const e of [...pair.edits].sort((a,b)=>b.at-a.at)){
      if(b.slice(e.at,e.at+e.after.length)!==e.after)inverse=false;
      b=b.slice(0,e.at)+e.before+b.slice(e.at+e.after.length);
    }
    if(b!==pair.before)inverse=false;
  }
  const hist=JSON.parse(B.history.body), first=JSON.parse(B.first.body), manual=JSON.parse(B.manual.body);
  add("Complete construction and qualified source-only history",
    inverse && C.creation_pairs.length===2 && bodies.size===3 &&
    C.creation_pairs[0].after===S && C.creation_pairs[1].after===A &&
    first.source.body===S && first.audit.body===A &&
    hist.selected_source_corrections===0 && hist.source_comparison_invocations===0 &&
    manual.topics.length===14 && manual.adapters.length===2 &&
    I.source_comparisons_before_freeze===0 && I.native===0 && I.provider_replay===0 &&
    !/\b(sorry|admit|axiom|native_decide)\b/.test(S),
    {creation:{pairs:2,stages:2,positions:2,completeBodies:3},manualTopics:14,native:0,providerReplay:0});
  const passed=checks.filter(c=>c.pass).length;
  return {schema:"p196-literal196010-source-comparison-v1",
    status:passed===checks.length?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_OBSERVATION",
    first_invocation:true,total:checks.length,passed,failed:checks.length-passed,checks,
    qualification:"One new bounded source/type/API review only; no Lean, native, model, inverse/rank enumeration, raw/provider/ancestor checker replay."};
}
