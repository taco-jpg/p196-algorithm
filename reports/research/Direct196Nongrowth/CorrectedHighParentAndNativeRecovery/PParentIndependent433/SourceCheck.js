function reviewO10911R1Source433(input) {
  "use strict";
  const observations=[];
  const need=(v,m)=>{if(!v)throw new Error(m);};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const count=(s,t)=>s.split(t).length-1;
  const body=r=>{const sha=input.roles[r];need(!!input.pool[sha],"missing role "+r);return input.pool[sha].body;};
  const json=r=>JSON.parse(body(r));
  const U=Function(body("byte_utility")+";return P196RawDataBytes;")();
  const D=Function(body("declaration_parser")+";return parseDH16Declaration;")();
  const A=Function(body("audit_parser")+";return parseZeroSixteenAudits437;")();
  const s=body("source"),old=body("original_source"),audit=body("audit");
  const raw="ten_nine_eleven_zero_eight_nine_nongrowing_profile";
  const canonical="numeric_ten_nine_eleven_zero_eight_nine_parents";
  const ns="P196.Direct196Nongrowth.TenNineElevenZeroHighParents";
  const provider="numeric_ten_zero_nine_eleven_nongrowing";
  const scalar=["column_ten_zero_zero","column_nine_zero_zero","column_eleven_zero_one","column_zero_one_one","column_eight_one_one"];
  function group(name,fn){try{fn();observations.push({name,pass:true});}catch(e){observations.push({name,pass:false,error:String(e)});}}
  group("exact selected source and complete author custody",()=>{
    need(input.roles.source==="a2e4ded01946fe6d85672b1ab6a62d5462d2222d","selected source");
    need(input.roles.audit==="242da7b318bcabde262f0c917341011f8aa90804","audit");
    need(input.roles.original_source==="468922b5acc02ec8dc60c28a968c909e0404975a","original");
    for(const [sha,x] of Object.entries(input.pool)){
      const r=U.rawIdentity(U.utf8Encode(x.body,33554432));
      need(r.computed_git_blob===sha && r.bytes===x.record.bytes && r.sha256===x.record.sha256,"whole body "+sha);
    }
    const c=json("author_complete"),b=json("author_binding");
    need(c.selected.source.git_blob===input.roles.source && c.selected.audit.git_blob===input.roles.audit,"author selection");
    need(b.complete.git_blob===input.roles.author_complete && b.source.git_blob===input.roles.source && b.audit.git_blob===input.roles.audit,"binding");
    need(c.members.length===c.member_count,"complete member list");
    for(const m of c.members){const x=input.pool[m.pin.git_blob];need(x && x.record.bytes===m.pin.bytes && x.record.sha256===m.pin.sha256,"author member "+m.path);}
  });
  group("two-span repair and complete creation history",()=>{
    const inv=json("repair_inverse");need(inv.edits.length===2,"repair span count");
    let forward=old;for(const e of inv.edits){need(count(forward,e.before)===1,"unique old span");forward=forward.replace(e.before,e.after);}
    need(forward===s,"exact forward source");
    let backward=s;for(const e of [...inv.edits].reverse()){need(count(backward,e.after)===1,"unique new span");backward=backward.replace(e.after,e.before);}
    need(backward===old,"exact reverse source");
    need(inv.first_source.git_blob===input.roles.original_source && inv.selected_source.git_blob===input.roles.source,"repair bindings");
    need(inv.audit_unchanged.git_blob===input.roles.audit && inv.added_public_premises===0,"unchanged audit/public premises");
    const b0=json("author_first_build"),b1=json("author_selected_build");
    need(b0.source===old && b1.source===s && b0.audit===audit && b1.audit===audit,"whole construction operands");
    for(const n of [...scalar,"fringe_carry_equations","fringe_nongrowing_equation",canonical]){
      need(D(old,n).declaration===D(s,n).declaration,"unchanged declaration "+n);
    }
    need(D(old,"column_nine_one_one").proof===D(s,"column_nine_one_one").proof,"tail proof unchanged");
  });
  group("full6 and full12 public interfaces and imported audits",()=>{
    const as=A(audit);need(as.length===2,"two audit examples");
    const names=[raw,canonical],expected=[["q","N","hq","hN","hNG","hWord"],["n","t","hn","ht","p","o","P","O","hp","ho","hO","hWord"]];
    for(let i=0;i<2;i++){
      const d=D(s,names[i]);
      need(JSON.stringify(d.args)===JSON.stringify(expected[i]),"public arguments "+names[i]);
      need(JSON.stringify(as[i].args)===JSON.stringify(expected[i]),"audit arguments "+names[i]);
      need(d.type===D(old,names[i]).type,"literal public type "+names[i]);
      need(norm(d.header)===norm(as[i].header) && norm(d.result)===norm(as[i].result),"complete audit type "+names[i]);
      need(norm(as[i].proof)===ns+"."+names[i]+" "+expected[i].join(" "),"full applied audit "+names[i]);
      need(audit.includes("#print axioms "+ns+"."+names[i]),"axiom query "+names[i]);
    }
    need(audit.startsWith("import "+ns+"\n"),"audit import");
    need(s.includes("namespace "+ns+"\n"),"selected namespace");
    const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    need(!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(clean),"proof-hole or alternate execution token");
  });
  group("actual coefficient bound and complete raw carry chain",()=>{
    const d=D(s,raw),h=D(s,"column_nine_one_one");
    need(JSON.stringify(h.args)===JSON.stringify(["x","a","b","hx","hb","hl","hr","he"]),"tail helper full8");
    need(norm(h.header).includes("(hx : x ≤ 18)"),"explicit coefficient bound");
    need(norm(d.proof).includes("column_nine_one_one (q 4) (carry q 5) (backCarry q N 5) (hq.2.2.1 4 (hIndex 4 (by decide))) (hBit 5)"),"actual q4 bound supplied");
    need(norm(d.proof).includes("carry_bounded q N hq.2.2.1 (N - i) (Nat.sub_le N i)"),"reflected-bit domain");
    need(norm(d.proof).includes("Nat.lt_of_lt_of_le hi hN"),"five-column room");
    for(let i=0;i<5;i++){
      need(norm(d.proof).includes("fringe_carry_equations q N "+i+" hq (hIndex "+i+" (by decide))"),"same carry column "+i);
      need(norm(d.proof).includes("fringe_nongrowing_equation q N "+i+" hq (hIndex "+i+" (by decide)) hNG"),"same balance column "+i);
    }
    const expected=String.raw`q 0 = 5 ∧ q 1 = 4 ∧ q 2 = 15 ∧ q 3 = 9 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧ carry q 5 = 1 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 1 ∧ backCarry q N 3 = 1 ∧ backCarry q N 4 = 1 ∧
      ((nextColumns q N 4 = 8 ∧ q 4 = 13 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 14 ∧ backCarry q N 5 = 0))`;
    need(norm(d.result)===norm(expected),"all raw correlated fields");
    need(D(s,"fringe_carry_equations").declaration===D(body("supplier_source"),"fringe_carry_equations").declaration,"literal accepted carry adapter");
    need(norm(D(s,"fringe_nongrowing_equation").proof).includes("next_column_no_overflow q N i hi hq.2.2.2.1 hNG"),"Foundation nongrowth API");
    need(norm(D(body("foundation"),"next_column_no_overflow").result).includes("2 * q i + carry q i + carry q (L - 1 - i)"),"current carry on RHS");
  });
  group("SAME canonical supplier and bounded output transport",()=>{
    const d=D(s,canonical),p=D(body("supplier_source"),provider);
    need(JSON.stringify(p.args)===JSON.stringify(["n","t","hn","ht","m","l","M","L","hm","hl","hL","hWord"]),"accepted full12 interface");
    const proof=norm(d.proof);
    need(proof.includes("P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound."+provider+" n t hn ht p o P O hp ho (by omega) ⟨h0, Or.inr h1, h2⟩"),"exact SAME full12 application");
    need(proof.includes("obtain ⟨_hO4, _hP4, hNG, hPO, hWidth, hMap⟩"),"supplier result order");
    need(proof.includes("have hP5 : 5 ≤ P := by rw [hPO] exact hO"),"derived predecessor width");
    need(proof.includes("NormalizationBridge.canonical_admissible (orbit n (t - 1)) p P hp"),"same predecessor admissibility");
    for(let i=0;i<4;i++)need(proof.includes("(hMap "+i+" (hIndex "+i+" (by decide))).trans h"+i),"output join "+i);
    need(proof.includes(raw+" (columnSum p P) P hpA hP5 hNG hOut"),"exact raw full6 application");
    need(proof.includes("rw [hMap 4 (hIndex 4 (by decide))] at hProfile"),"tail join");
    need(proof.includes("exact ⟨hP5, hNG, hPO, hWidth, hMap, hProfile⟩"),"complete returned map and profile");
    need(!/\b(?:canonical_exists|choose|by_contra)\b/.test(d.proof),"unexpected witness reselection or tactic");
    need(norm(d.header).includes("(ht : 1 ≤ t)") && norm(d.header).includes("(hO : 5 ≤ O)"),"original time and width boundary");
  });
  group("accepted supplier receipt bound without execution",()=>{
    const r=json("supplier_native_result"),c=json("supplier_native_complete");
    need(r.status==="THREEPASS_EXACT_SELECTED_TARGET" && r.stages.length===3 && r.stages.every(x=>x.status==="PASS"),"existing three stages");
    need(r.selected.source.git_blob===input.roles.supplier_source && r.selected.audit.git_blob===input.roles.supplier_audit,"native selected identities");
    need(r.selected_and_dependency_unchanged===true && r.stages[2].sorryAx_present===false,"native unchanged/no sorryAx");
    need(c.result===input.roles.supplier_native_result && c.source===input.roles.supplier_source && c.audit===input.roles.supplier_audit,"complete native binding");
    need(r.stages[2].stdout.git_blob===input.roles.supplier_native_audit_log,"whole audit log binding");
    const lists=[...body("supplier_native_audit_log").matchAll(/depends on axioms:\s*\[([^\]]*)\]/g)].map(x=>x[1].split(",").map(y=>y.trim()));
    need(lists.length===2 && lists.every(x=>JSON.stringify(x)===JSON.stringify(["propext","Classical.choice","Quot.sound"])),"exact standard axiom lists");
    need(s.startsWith("import P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound\n"),"selected accepted import");
  });
  group("failed original contract and focused author history preserved",()=>{
    const f=json("author_original_report"),r=json("author_focused_report"),h=json("author_history"),ce=json("author_counterexample"),ours=json("original_finding");
    need(f.summary.status==="FAIL_SOURCE_REVIEW" && f.checks.length===117 && f.checks.filter(x=>x.pass).length===116,"first author117 history");
    need(f.checks.filter(x=>!x.pass).length===1 && f.checks.find(x=>!x.pass).check==="column_nine_one_one:x_gt_unsat","actual original defect");
    need(r.summary.new_checks===75 && r.checks.length===75 && r.checks.every(x=>x.pass),"focused75 history");
    need(r.summary.reused_universal_contracts===5 && r.summary.reused_contradictions===25 && r.native_attempts===0,"no old contract replay claim");
    need(h.totals.author_executions===2 && h.totals.author_failures===1 && h.totals.native_attempts===0,"complete author accounting");
    need(JSON.stringify(ce.variables)===JSON.stringify({x:19,a:2,b:0}) && JSON.stringify(ours.counterexample)===JSON.stringify({x:19,a:2,b:0}),"both original counterexamples");
    need(input.discovery_qualification.earlier_event===14920 && input.discovery_qualification.our_relay_event===14931,"earlier author discovery preserved");
    need(input.comparison_policy.comparisons_before_freeze===0 && input.comparison_policy.author_replay===0 && input.comparison_policy.native_execution===0,"review execution boundary");
    const m=json("manual");
    need(m.source.computed_git_blob===input.roles.source && m.original_source.computed_git_blob===input.roles.original_source,"manual selected/original binding");
    need(m.scalar_assessments.find(x=>x.name==="column_nine_one_one").original_status==="FALSE_AS_STATED_IN_R0","manual original defect retained");
  });
  return {schema:"p196-independent-O10911089-bounded-checks-v1",status:observations.every(x=>x.pass)?"PASS_SOURCE_ONLY_R1":"FAIL_SOURCE_OBSERVATION",observations,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),source:input.selection.source,audit:input.selection.audit,invocation:1,author_comparisons_replayed:0,provider_execution:0,scalar_execution:0,inverse_enumeration:0,rank_propagation:0,native_execution:0};
}
