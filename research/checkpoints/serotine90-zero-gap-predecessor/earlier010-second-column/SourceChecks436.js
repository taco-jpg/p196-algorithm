function checkEarlier010Author436(I,U) {
  const checks=[];
  const check=(name,ok,details)=>checks.push({name,pass:!!ok,details});
  const B=I.bodies, S=B.selected_source.body, A=B.selected_audit.body;
  const compact=s=>s.replace(/\s+/g," ").trim();
  const names=["physical010_second_profiles","middle_profile","ten_profile","eleven_profile","ten_nine_profile"];
  const full=[9,9,10,10,11];
  const selected={source:"f196122a7d036bf965d2d4b1c3a2634dace98225",audit:"0a59e7083f3146111792a656b1e3000c4d5d9367"};
  check("Exact selected pair and all thirteen direct bodies",
    Object.keys(B).length===13 && Object.values(B).every(v=>{
      const r=U.rawIdentity(U.utf8Encode(v.body,33554432));
      return r.computed_git_blob===v.record.computed_git_blob &&
        r.bytes===v.record.bytes && r.sha256===v.record.sha256;
    }) && B.selected_source.record.computed_git_blob===selected.source &&
      B.selected_audit.record.computed_git_blob===selected.audit,
    {bodies:Object.keys(B).length,selected});
  check("Canonical Foundation-only module and source integrity",
    (S.match(/^import /gm)||[]).length===1 &&
    S.startsWith("import P196.Foundations.LychrelDigitSums\n") &&
    S.includes("namespace P196.Direct196Nongrowth.Earlier010SecondColumn\n") &&
    S.includes("open DecimalDigits FoldedDecimal NormalizationBridge\n") &&
    !/\b(sorry|admit|axiom|native_decide)\b/.test(S) &&
    [...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]).join("|")===names.join("|"),
    {publicEndpoints:names.length,imports:1,proofPlaceholders:false});
  const raw=I.public_headers[0];
  check("Raw full9 exact modes, SAME widths and L2 boundary",
    raw.name===names[0] && raw.args.join(" ")==="u L hu hL hu0 hcU hcV hcR hG" &&
    raw.header.includes("(hL : 2 ≤ L) (hu0 : u 0 = 7)") &&
    raw.header.includes("(hcU : carry u L = 0)") &&
    raw.header.includes("(hcV : carry (nextColumns u L) L = 1)") &&
    raw.header.includes("(hcR : carry (nextColumns (nextColumns u L) L) (L + 1) = 0)") &&
    raw.header.includes("let v := nextColumns u L\n") &&
    raw.header.includes("let r := nextColumns v L\n") &&
    raw.header.includes("let g := nextColumns r (L + 1)\n") &&
    !/Original24|HeadCases|Guard/.test(raw.header),
    {fullArguments:9,widths:["L","L","L+1","L+1"],additionalCallerGuard:false});
  const ps=S.indexOf("def SecondProfiles ");
  const pe=S.indexOf("\nprivate theorem",ps);
  const expectedProfile="def SecondProfiles (x y z a w b k j : Nat) : Prop := x + b ≤ 9 ∧ y ≤ 18 ∧ b ≤ 1 ∧ k ≤ 1 ∧ j ≤ 1 ∧ y = 2 * x + b ∧ z + 10 * ((y + 1) / 10) = y + 5 + (y + k) / 10 ∧ a = 10 + (z + j) / 10 ∧ w + 10 * (z / 10 + (z + j) / 10) = 2 * z + j";
  check("Complete factored physical profile without a selected subcase",
    ps>=0 && pe>ps && compact(S.slice(ps,pe))===compact(expectedProfile),
    {profileArguments:8,bitBounds:["b≤1","k≤1","j≤1"],middleGrowthShift:5});
  const M=JSON.parse(B.author_manual.body);
  const priv=[...S.matchAll(/^private theorem (\w+)/gm)].map(m=>{
    const end=S.indexOf(" := by\n",m.index);
    const header=S.slice(m.index,end);
    const nats=[...header.matchAll(/\(([\w ]+)\s*:\s*Nat\)/g)]
      .reduce((n,b)=>n+b[1].trim().split(/\s+/).length,0);
    return {name:m[1],nats,header};
  });
  check("All eleven scalar specifications have complete bounded manual assessments",
    priv.length===11 && Math.max(...priv.map(v=>v.nats))===5 &&
    priv.every(v=>M.helpers.some(h=>h.name===v.name && typeof h.assessment==="string")) &&
    priv.find(v=>v.name==="scalar_u_window").header.includes("(_hx : x ≤ 18) (_hb : b ≤ 1)") &&
    priv.find(v=>v.name==="scalar_middle").header.includes("(hy : y ≤ 18) (hk : k ≤ 1)") &&
    priv.find(v=>v.name==="scalar_heads").header.includes("(_hb : b ≤ 1) (_he : e ≤ 1)"),
    {helpers:priv.map(v=>({name:v.name,natParameters:v.nats})),manualTopics:M.topics.length});
  const api=[
    "theorem carry_bounded (q : Nat → Nat) (L : Nat)",
    "theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)",
    "theorem next_column_overflow_outer (q : Nat → Nat) (L : Nat)",
    "theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)",
    "theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)",
    "theorem admissible_next (q : Nat → Nat) (L : Nat) (ha : Admissible L q)"
  ];
  const portText=[
    "simpa only [nextWidth, hcU, if_true] using admissible_next u L hu",
    "simpa only [nextWidth, hcV, Nat.one_ne_zero, if_false] using admissible_next v L hv",
    "have huHighEq' : 0 = (u 1 + carry u (L - 2)) / 10",
    "have hvHighEq' : carry v (L - 1) = (v 1 + carry v (L - 2)) / 10",
    "have hrHighEq' : carry r L = (r 1 + carry r (L - 1)) / 10",
    "next_column_overflow_interior v L 1 (by decide) (by omega)",
    "scalar_growth_reduce (r 1) ((v 1 + 1) / 10)"
  ];
  const OM=JSON.parse(B.operand_map.body);
  check("Literal Foundation API and actual low/reflected index bindings",
    api.every(v=>B.foundation.body.includes(v)) && portText.every(v=>S.includes(v)) &&
    OM.reused_interfaces.includes("DecimalDigits.carry_bounded") &&
    OM.actual_ports.length===9 &&
    raw.header.includes("carry r L = (r 1 + carry r (L - 1)) / 10"),
    {foundation:B.foundation.record.computed_git_blob,actualPorts:OM.actual_ports.length,donorProofReplay:0});
  const headersComplete=I.public_headers.length===5 && I.public_headers.every((h,i)=>{
    const start=S.indexOf("theorem "+h.name+"\n");
    const stop=S.indexOf(" := by\n",start);
    const actual=S.slice(start+"theorem ".length+h.name.length,stop);
    return h.name===names[i] && h.full_argument_count===full[i] &&
      h.args.length===full[i] && actual===h.header &&
      A.includes("example"+actual+" :=\n  "+h.name+" "+h.args.join(" ")+"\n") &&
      A.includes("#print axioms P196.Direct196Nongrowth.Earlier010SecondColumn."+h.name);
  });
  check("All five full imported audits and complete let-bound public results",
    headersComplete && (A.match(/^example\b/gm)||[]).length===5 &&
    (A.match(/^#print axioms /gm)||[]).length===5 &&
    I.public_headers[1].header.includes("4 ≤ z ∧ z ≤ 14 ∧") &&
    I.public_headers[2].header.includes("8 ≤ w ∧ w ≤ 18") &&
    I.public_headers[3].header.includes("w ≤ 9") &&
    I.public_headers[4].header.includes("x = 4 ∧ y = 9 ∧ z = 4 ∧ b = 1 ∧ k = 0 ∧ j = 1 ∧"),
    {fullArguments:full,proofSeparator:":= by",letBindingsFullyRead:true});
  const V=JSON.parse(B.construction_inverse.body);
  let inverseOK=true,positions=0,stages=0;
  const complete=new Set();
  for(const pair of V.pairs) {
    for(const stage of pair.stages) {
      stages++; positions+=stage.edits.length;complete.add(stage.before);complete.add(stage.after);
      let forward=stage.before;
      for(const e of [...stage.edits].sort((a,b)=>b.at-a.at)) {
        if(forward.slice(e.at,e.at+e.before.length)!==e.before)inverseOK=false;
        forward=forward.slice(0,e.at)+e.after+forward.slice(e.at+e.before.length);
      }
      if(forward!==stage.after)inverseOK=false;
      let shift=0;
      const reversed=[...stage.edits].sort((a,b)=>a.at-b.at).map(e=>{
        const r={at:e.at+shift,before:e.after,after:e.before};
        shift+=e.after.length-e.before.length;
        return r;
      });
      let backward=stage.after;
      for(const e of reversed.sort((a,b)=>b.at-a.at)) {
        if(backward.slice(e.at,e.at+e.before.length)!==e.before)inverseOK=false;
        backward=backward.slice(0,e.at)+e.after+backward.slice(e.at+e.before.length);
      }
      if(backward!==stage.before)inverseOK=false;
    }
  }
  check("Complete two-file creation and six-spelling inverse",
    inverseOK && V.pairs.length===2 && stages===3 && positions===8 && complete.size===4 &&
    V.pairs[0].stages.at(-1).after===S && V.pairs[1].stages.at(-1).after===A,
    {pairs:V.pairs.length,stages,positions,completeBodies:complete.size});
  const H=JSON.parse(B.author_history.body), F=JSON.parse(B.first_complete.body);
  check("Exact first-pair freeze and complete qualified history",
    F.source.body===S && F.audit.body===A &&
    F.invocation_counts.author_comparison===0 &&
    H.author_comparison.dispatches===0 &&
    H.selected_corrections_after_first_complete===0 &&
    H.pre_freeze_correction.count===6 &&
    H.precomparison_metadata[0].after==="DecimalDigits.carry_bounded" &&
    I.source_comparison_invocations_before_freeze===0 &&
    I.native===0 && I.model===0 && I.inverse_enumeration===0 && I.rank===0,
    {firstComplete:B.first_complete.record.computed_git_blob,native:0,model:0,mathematicalInverseEnumeration:0,rank:0});
  const passed=checks.filter(c=>c.pass).length;
  return {schema:"p196-earlier010-author-comparison-v1",
    status:passed===checks.length?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_OBSERVATION",
    first_invocation:true,total:checks.length,passed,failed:checks.length-passed,checks,
    qualifications:["Text/API and bounded manual mathematical source review only.","No Lean, native, finite model, rank or inverse enumeration was executed.","Legacy HeadCases and donor proofs were not replayed."]};
}
