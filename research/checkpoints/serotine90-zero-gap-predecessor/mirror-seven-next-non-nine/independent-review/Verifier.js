"use strict";
function verifyMirrorSevenSourcePeer(I) {
  const U = Function(I.byte_utility.source + ";return P196RawDataBytes;")();
  const checks = [];
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (name, pass, evidence=null) => checks.push({name,pass:!!pass,evidence});
  const id = s => U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const count = (s,t) => s.split(t).length-1;
  const compact = s => s.replace(/\s+/g," ").trim();
  const pins = {
    generic:"ba24e15d988e2222866c565ea7793ad3ce259420",
    actual:"e949074bf0695e95b6683608d690fe76c57c7708",
    genericAudit:"7ac4c696a8c1cbca8667a6aad2ac6a5341f42904",
    actualAudit:"5c6b12fb2f52d5e739b3a7234d6ce38d87af8fcd",
    types:"4688e4cebbe506d4d16184e3033dca7945251e09",
    api:"cf0c0af04667b3083a8d60ead0fe03be0247ac74",
    closure:"3c2fe52202e67566fc827ffce7132b09e40dba5d",
    notes:"77e25fcb33b619c692acc6fa5f487c21a201d103",
    parentIndex:"a16a0c826a02023ee207251b52cc278007e374c5"
  };
  check("review input schema",I.schema==="p196-mirror-seven-independent-source-review-input-v1");
  check("selected byte utility",id(I.byte_utility.source).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  for (const [name,pin] of Object.entries(pins)) {
    const f=I.files[name],z=id(f.content);
    check("exact saved "+name,f.git_blob===pin && z.computed_git_blob===pin && z.bytes===f.bytes && z.sha256===f.sha256,z);
  }
  const API=JSON.parse(I.files.api.content),T=JSON.parse(I.files.types.content),
    C=JSON.parse(I.files.closure.content),P=JSON.parse(I.files.parentIndex.content);
  const G=I.files.generic.content,A=I.files.actual.content;
  const PG="P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture";
  const PA="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture";
  const M="P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture";
  const Clock="P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock";
  const F=I.sources["P196.Foundations.LychrelDigitSums"];
  function header(s,name) {
    const start=s.indexOf("theorem "+name+"\n");
    if(start<0)throw Error("missing theorem "+name);
    const end=s.indexOf(" := by",start);
    if(end<0)throw Error("missing complete proof boundary "+name);
    return s.slice(start,end);
  }
  function binders(h,name) {
    let i=("theorem "+name).length; const groups=[],names=[];
    while(i<h.length) {
      while(/\s/.test(h[i]||""))i++;
      if(h[i]===":")return {groups,names,tail:h.slice(i+1)};
      if(h[i]!=="(")throw Error("unexpected caller boundary "+h.slice(i,i+30));
      const start=++i;let depth=1;
      while(i<h.length&&depth){if(h[i]==="(")depth++;if(h[i]===")")depth--;i++;}
      if(depth)throw Error("unclosed caller group");
      const group=h.slice(start,i-1),colon=group.indexOf(":");
      if(colon<0)throw Error("untyped caller");
      const ns=group.slice(0,colon).trim().split(/\s+/);
      if(ns.some(n=>!/^[A-Za-z][A-Za-z0-9_]*$/.test(n)))throw Error("unexpected binder");
      groups.push(group);names.push(...ns);
    }
    throw Error("missing result");
  }
  const GH=header(G,API.generic.theorem),AH=header(A,API.actual.theorem);
  const oldName="actual196_five_two_seven_nine_mirror_forward_departure";
  const PH=header(I.sources[PA],oldName);
  const GB=binders(GH,API.generic.theorem),AB=binders(AH,API.actual.theorem),PB=binders(PH,oldName);
  check("literal full20 generic header",GH===API.full_types.generic && GH===T.types.generic);
  check("literal full13 actual header",AH===API.full_types.actual && AH===T.types.actual);
  check("generic all20 caller names",eq(GB.names,I.expected.generic_inputs)&&GB.names.length===20);
  check("actual all13 caller names",eq(AB.names,I.expected.actual_inputs)&&AB.names.length===13);
  check("full arity metadata",eq(T.full_arities,[20,13])&&API.generic.explicit_inputs===20&&API.actual.explicit_inputs===13);
  for (const kind of ["generic","actual"]) {
    const entry=API[kind],source=I.files[kind],audit=I.files[kind+"Audit"];
    const h=kind==="generic"?GH:AH,b=kind==="generic"?GB:AB;
    check(kind+" API source identity",eq(entry.source,id(source.content)));
    check(kind+" API audit identity",eq(entry.audit,id(audit.content)));
    check(kind+" full imported example boundary",count(audit.content,h.replace("theorem "+entry.theorem,"example")+" := by")===1);
    check(kind+" full imported call arguments",compact(audit.content).includes("exact "+entry.theorem+" "+b.names.join(" ")));
    check(kind+" sole imported audit example",(audit.content.match(/^example\b/gm)||[]).length===1);
    check(kind+" public axiom-print endpoints",count(source.content,"#print axioms "+entry.theorem)===1 && count(audit.content,"#print axioms "+entry.theorem)===1);
    check(kind+" one public theorem and no new declarations",(source.content.match(/^theorem /gm)||[]).length===1 && !/^(?:private theorem|def |axiom |opaque |constant |instance |macro |syntax |unsafe )/m.test(source.content));
    check(kind+" ordinary source-only tactics",!/\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b|set_option\s+debug\.|skipKernelTC/.test(source.content));
    check(kind+" fixed options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>count(source.content,"set_option "+x)===1));
    check(kind+" namespace equals selected module",count(source.content,"namespace "+entry.module+"\n")===1&&source.content.includes("\nend "+entry.module+"\n"));
  }
  check("all13 original actual caller groups exact",eq(AB.groups,PB.groups));
  const appendix=" ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 → columnSum d W (j+1) ≠ 9)";
  check("entire old result plus one exact conditional",AB.tail===PB.tail+appendix);
  check("generic conclusion retains its entire profile",GB.tail.trim()==="MirrorForwardDepartureProfile v q p d r V W i ∧ d (i+1) ≠ 9");

  function lastTuple(s) {
    const all=[...s.matchAll(/^  exact ⟨([^\n]+)⟩$/gm)];
    if(!all.length)throw Error("missing constructor");
    return all[all.length-1][1].split(",").map(x=>x.trim());
  }
  const oldTuple=lastTuple(I.sources[PA]),newTuple=lastTuple(A);
  const obtained=(A.match(/  obtain ⟨([^\n]+)⟩ :=\n/)||[])[1]?.split(",").map(x=>x.trim());
  check("all79 obtained parent components exact",oldTuple.length===79&&eq(obtained,oldTuple));
  check("all80 returned components exact",newTuple.length===80&&eq(newTuple,oldTuple.concat("hMirrorSeven")));
  check("no duplicate inherited constructor names",new Set(oldTuple).size===79);
  check("eleven original witnesses retained",I.expected.witnesses.length===11&&I.expected.witnesses.every(x=>oldTuple.includes(x)));
  check("68 old facts and69 current facts",oldTuple.length-I.expected.witnesses.length===68&&newTuple.length-I.expected.witnesses.length===69&&API.actual.retained_facts===68&&API.actual.new_facts===69);
  check("API constructor counts",API.actual.retained_constructor_components===79&&API.actual.new_constructor_components===80);
  check("old clock evidence retained before elimination",A.includes("  have hClockCopy := hclock\n  rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩")&&newTuple.includes("hclock"));
  const clockPrefix="def TwoElevenIncomingClockProfile (v q : Nat → Nat) (V Q : Nat) : Prop :=\n  4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧";
  check("clock fourth and fifth projections match exact definition",I.sources[Clock].includes(clockPrefix));
  check("one parent actual invocation",count(A,PA+"."+oldName)===1&&compact(A).includes(PA+"."+oldName+" k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3"));
  const application="exact (mirror_seven_forces_next_target_non_nine (columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) (columnSum r W) V W j hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd hMirrorForwardProfile hSeven).2";
  check("one full20 generic application on the SAME rows",compact(A).includes(application)&&count(A,"exact (mirror_seven_forces_next_target_non_nine")===1);
  check("universal same-profile condition introduced literally",A.includes("    intro j hMirrorForwardProfile hSeven"));
  check("no new canonical witness choice or orbit reconstruction",!/\bcanonical_exists\b|\bchoose\b|\bClassical\.choose\b|\borbit_add\b|\bsubst\b/.test(A));
  check("no new age or caller row premise",eq(API.actual.added_hypotheses,[])&&API.actual.same_rows_and_witnesses===true&&AB.names.length===PB.names.length);
  const nodeMap=new Map(C.nodes.map(n=>[n.module,n]));
  check("23 unique closure nodes",C.nodes.length===23&&nodeMap.size===23&&API.closure_modules===23&&Object.keys(I.sources).length===23);
  const imports=s=>(s.match(/^import P196\.[^\s]+$/gm)||[]).map(x=>x.slice(7));
  for(const n of C.nodes) {
    const body=I.sources[n.module],actual=id(body);
    check("closure source "+n.module,eq(actual,n.source),actual.computed_git_blob);
    check("literal project imports "+n.module,eq(imports(body),n.imports),n.imports);
  }
  check("selected root bodies equal closure bodies",I.sources[API.generic.module]===G&&I.sources[API.actual.module]===A);
  check("direct generic import unchanged parent profile",eq(imports(G),[PG]));
  check("direct actual imports exact generic and parent actual",eq(imports(A),[API.generic.module,PA]));
  check("only standard import outside project closure",C.nodes.every(n=>(I.sources[n.module].match(/^import [^\s]+$/gm)||[]).every(l=>l==="import Std"||l.startsWith("import P196."))));
  const visited=new Set(),active=new Set();let acyclic=true,closed=true;
  function visit(m){if(active.has(m)){acyclic=false;return;}if(visited.has(m))return;const n=nodeMap.get(m);if(!n){closed=false;return;}active.add(m);for(const d of n.imports)visit(d);active.delete(m);visited.add(m);}
  visit(API.generic.module);visit(API.actual.module);
  check("complete reachable acyclic23 source graph",closed&&acyclic&&visited.size===23);
  const order=new Map(C.nodes.map((n,i)=>[n.module,i]));
  check("closure is in dependency order",C.nodes.every(n=>n.imports.every(d=>order.get(d)<order.get(n.module))));
  check("effective679 source binding retained",nodeMap.get("P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile").source.computed_git_blob==="679145c7099c9b240474804fc64104377522ada9");
  check("effective5207 clock binding retained",nodeMap.get(Clock).source.computed_git_blob==="5207a3b59edc247497c92b80195729de356335ed");
  check("Foundation selected8a source",nodeMap.get("P196.Foundations.LychrelDigitSums").source.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("full parent507eea source authority",nodeMap.get(PG).source.computed_git_blob==="507eea9eaeac8ec55925169f6c1ba8dbc7b72d71"&&eq(id(I.sources[PG]),{bytes:P.source_identities[0].bytes,computed_git_blob:P.source_identities[0].computed_git_blob,sha256:P.source_identities[0].sha256}));
  check("full parent2a800 source authority",API.actual.parent==="2a800f2dfb4351ba1818896e875a3693774a6ab4"&&eq(id(I.sources[PA]),{bytes:P.source_identities[1].bytes,computed_git_blob:P.source_identities[1].computed_git_blob,sha256:P.source_identities[1].sha256}));
  check("parent pending peer retained without invented authority",P.status==="SOURCE_ONLY_NATIVE_PENDING"&&P.independent_peer===null&&P.runtime.native===null);
  check("new API native authority remains NULL",API.status==="SOURCE_ONLY_NATIVE_PENDING"&&API.native===null&&API.new_provider_acquisitions===0&&T.status==="SOURCE_ONLY_NATIVE_PENDING");
  check("all prohibited review actions remain false",Object.values(I.operations).every(x=>x===false));

  const foundationHeaders = {
    carry_bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1 := by",
    folded_delay_update:"theorem folded_delay_update (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10 := by",
    folded_emission_overflow:"theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i) := by",
    folded_carry_transition:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by",
    next_column_no_overflow:"theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i) := by"
  };
  for(const [name,h]of Object.entries(foundationHeaders))
    check("exact accepted public law "+name,count(F,h)===1&&!F.includes("private "+h));
  check("admissibility bound and symmetry projections",F.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  const mirrorPrefix="def MirrorFirstDepartureProfile\n    (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  let α := carry q (W-(i+1))\n  let β := carry p (W-(i+1))\n  let γ := carry v (V-(i+1))\n  i+1 < V ∧ 4 ≤ v i ∧ v i ≤ 8 ∧\n  α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧\n  carry v (i+1) = 0 ∧ carry q (i+1) = 1 ∧\n  q i = v i+10 ∧ p i = 2*v i+α ∧\n  d i+10*(carry p (i+1)+1) = 2*p i+β ∧";
  check("mirror twelve-field projection prefix",I.sources[M].includes(mirrorPrefix));
  check("forward six-field projection prefix",I.sources[PG].includes("MirrorFirstDepartureProfile v q p d V W j ∧\n  carry d j = 0 ∧ carry d (W-j) = 1 ∧ carry r (W-j) = 1 ∧\n  δ ≤ 1 ∧"));
  check("exact forward7 correlated clause",I.sources[PG].includes("(v j = 7 ∧ α = 0 ∧ β = 1 ∧ q j = 17 ∧ p j = 14 ∧\n      d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1 ∧\n      carry r (W-(j+1)) = 1)"));
  const anchors=[
    ["entire profile retained before any destruction","  refine ⟨hProfile, ?_⟩\n  intro hNextNine\n  have hForwardCuts := hProfile"],
    ["forward profile destructure preserves all six slots","  dsimp only [MirrorForwardDepartureProfile] at hForwardCuts\n  rcases hForwardCuts with ⟨hMirror, _, _, _, _, hForwardCases⟩"],
    ["only4 and8 alternatives eliminated by literal7 equality","    rcases hForwardCases with hFour | hSevenCase | hEight\n    · have hFourValue := hFour.1\n      omega\n    · rcases hSevenCase with ⟨_, hAlpha, hBeta, _, hP, hD, _⟩\n      exact ⟨hAlpha, hBeta, hP, hD⟩\n    · have hEightValue := hEight.1\n      omega"],
    ["mirror room gamma and low cuts selected exactly","  rcases hMirror with ⟨hRoom, _, _, _, _, hGammaBound,\n    hVLowZero, hQLowOne, _, _, hDValue, _⟩"],
    ["p low initial carry derived from actual target equation","  have hPLowOne : carry p (i+1) = 1 := by\n    rw [hPFourteen, hDNine, hPHighOne] at hDValue\n    omega"],
    ["next source and target indices justified by room","  have hiV : i < V := by omega\n  have hjW : i+1 < W := by omega"],
    ["next successor index normalized","  have hNextIndex : (i+1)+1 = i+2 := by omega"],
    ["delayed reflected index normalized","  have hPreviousReflect : V-1-i = V-(i+1) := by omega"],
    ["next reflected index normalized","  have hNextReflect : W-1-(i+1) = W-(i+2) := by omega"],
    ["actual q next reflected bit bounded","  have hEtaBound := carry_bounded q W hq.2.2.1\n    (W-(i+2)) (Nat.sub_le W (i+2))"],
    ["actual p next reflected bit bounded","  have hThetaBound := carry_bounded p W hp.2.2.1\n    (W-(i+2)) (Nat.sub_le W (i+2))"],
    ["actual q next low bit bounded","  have hQLNextBound := carry_bounded q W hq.2.2.1 (i+2) (by omega)"],
    ["actual p next low bit bounded","  have hPLNextBound := carry_bounded p W hp.2.2.1 (i+2) (by omega)"],
    ["next p coefficient admissibility bound","  have hPBound := hp.2.2.1 (i+1) hjW"],
    ["delay uses preceding actual v7 cell","    have h := folded_delay_update v V i hiV hv.2.2.2.1\n    rw [hSeven, hPreviousReflect] at h\n    omega"],
    ["growing next emission uses hRoom and full SAME join","  have hEmission := folded_emission_overflow v V (i+1) hRoom hvG\n  rw [hvq (i+1) hjW, hVLowZero, hDelay] at hEmission"],
    ["q lower bound derives after physical emission","  have hQLower : 7 ≤ q (i+1) := by omega"],
    ["q high0 yields q upper9 at next actual cell","  have hQHigh := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).2\n  rw [hQHighZero, hNextReflect] at hQHigh\n  have hQUpper : q (i+1) ≤ 9 := by omega"],
    ["q next low recurrence is normalized with prior carry1","  have hQLow := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).1\n  rw [hNextIndex, hQLowOne] at hQLow"],
    ["q to p nongrowth emission keeps actual full join","  have hQP := next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG\n  rw [hqp (i+1) hjW, hNextIndex, hQLowOne, hQHighZero, hNextReflect] at hQP"],
    ["p next low recurrence normalized with derived carry1","  have hPLow := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).1\n  rw [hNextIndex, hPLowOne] at hPLow"],
    ["p to d actual join uses hypothesized next9 and high1","  have hPD := next_column_no_overflow p W (i+1) hjW hp.2.2.2.1 hpNG\n  rw [hpd (i+1) hjW, hNextNine, hNextIndex, hPLowOne, hPHighOne,\n    hNextReflect] at hPD"],
    ["final next14 contradiction uses all live normalized equations","  have hPNextFourteen : p (i+1) = 14 := by omega\n  omega"]
  ];
  for(const [name,t]of anchors)check(name,count(G,t)===1);
  const gbody=G.slice(G.indexOf(" := by",G.indexOf("theorem ")));
  check("no new induction or centre-shortcut in proof",!/\binduction\b|\bdecide\b|\bcenter\b|\beven_center\b|\bodd_center\b/.test(gbody));
  check("only inherited public arithmetic law names are called",!/\bforward_nine_ports\b|\bmirror_departure_forward_profile\b|\bClassical\./.test(gbody));
  check("generic physical three-edge hypotheses remain full joins",GB.groups.filter(x=>x.startsWith("hvq :")||x.startsWith("hqp :")||x.startsWith("hpd :")).every(x=>x.includes("∀ j, j < W → nextColumns")));
  const intervalCertificate={
    initial_p_low:{constant_target:9,constant_p:14,high:1,slope:10,solution:1},
    delayed_v:{minimum:7,maximum:7+1,modulus:10},
    p_next_low_zero:{P_upper:8,theta_upper:1,max_left:2*8+1,required_right:18},
    p_next_low_one:{twoP_lower:28-1,twoP_upper:28,P_lower:Math.ceil((28-1)/2),P_upper:Math.floor(28/2)},
    q_next_low_zero:{Q_lower:7,eta_lower:0,P_lower:2*7+1+0},
    q_next_low_one:{Q:9,eta_upper:1,P_upper:2*9+1+1-10}
  };
  check("symbolic initial p carry equation",9+10*(1+1)===2*14+1&&intervalCertificate.initial_p_low.slope!==0);
  check("symbolic growing delay below decimal modulus",intervalCertificate.delayed_v.maximum<10&&intervalCertificate.delayed_v.minimum===7);
  check("symbolic p low0 branch impossible",intervalCertificate.p_next_low_zero.max_left<intervalCertificate.p_next_low_zero.required_right);
  check("symbolic p low1 interval fixes14",intervalCertificate.p_next_low_one.P_lower===14&&intervalCertificate.p_next_low_one.P_upper===14);
  check("symbolic q low0 forces next p at least15",intervalCertificate.q_next_low_zero.P_lower===15&&intervalCertificate.q_next_low_zero.P_lower>14);
  check("symbolic q low1 forces next p at most10",intervalCertificate.q_next_low_one.P_upper===10&&intervalCertificate.q_next_low_one.P_upper<14);
  check("notes preserve conditional and source-only scope",I.files.notes.content.includes("SOURCE_ONLY_NATIVE_PENDING")&&I.files.notes.content.includes("Neither source has been compiled")&&I.files.notes.content.includes("All target-nine guards"));
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196-mirror-seven-independent-source-review-checks-v1",
    status:failed.length?"FAIL":"PASS_SOURCE_ONLY",
    checks_total:checks.length,passed:checks.length-failed.length,failed:failed.length,
    scope:{new_sources:2,full_arities:[20,13],explicit_arguments:33,project_closure:23,retained_components:79,returned_components:80,retained_facts:68,returned_facts:69},
    operations:I.operations,
    qualifications:[
      "Static source, full-header, audit, dependency and interval-certificate checks; no Lean elaboration or native result.",
      "The six fixed interval calculations do not enumerate source coefficients, carry tuples, rows or orbits.",
      "The parent mirror-forward index remains source-only with its independent-peer field NULL in that frozen record.",
      "No new author verifier or creation inverse was supplied in this bounded handoff, and no reproduction of those absent records is claimed."
    ],
    interval_certificate:intervalCertificate,checks
  };
}
