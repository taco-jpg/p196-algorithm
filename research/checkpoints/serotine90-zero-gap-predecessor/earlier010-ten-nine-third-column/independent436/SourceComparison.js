function independent010Third436(input,U) {
  const bodies=Object.fromEntries(input.direct_bodies.map(w=>[w.role,w]));
  const get=k=>{if(!bodies[k])throw Error("Missing direct role "+k);return bodies[k].body;};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const groups=[];
  const group=(name,fn)=>{try{const d=fn();groups.push({name,pass:d.pass,detail:d.detail});}catch(e){groups.push({name,pass:false,error:String(e)});}};
  function header(s,name){
    const mark="theorem "+name;
    const b=s.indexOf(mark); if(b<0)throw Error("Missing theorem "+name);
    const e=s.indexOf(" := by",b+mark.length); if(e<0)throw Error("Missing top-level proof separator "+name);
    return s.slice(b+mark.length,e);
  }
  function arity(h){
    let depth=0,start=-1,groups=[];
    for(let i=0;i<h.length;i++){
      if(h[i]===":"&&depth===0)break;
      if(h[i]==="("){if(depth===0)start=i+1;depth++;}
      if(h[i]===")"){depth--;if(depth===0){groups.push(h.slice(start,i));start=-1;}}
    }
    return groups.reduce((n,g)=>n+g.slice(0,g.indexOf(":")).trim().split(/\s+/).filter(Boolean).length,0);
  }
  function examples(s){
    const starts=[...s.matchAll(/^example\b/gm)].map(m=>m.index);
    return starts.map((b,i)=>{
      let e=i+1<starts.length?starts[i+1]:s.length;
      const ax=s.indexOf("\n#print",b);if(ax>=0&&ax<e)e=ax;
      const block=s.slice(b+7,e).trimEnd();const z=block.lastIndexOf(" :=");
      if(z<0)throw Error("Audit proof delimiter missing");
      return {type:block.slice(0,z),term:block.slice(z+3).trim()};
    });
  }
  function occurrences(s,t){const out=[];let k=0;while((k=s.indexOf(t,k))>=0){out.push(k);k+=t.length;}return out;}
  function hasAll(s,xs){return xs.every(x=>norm(s).includes(norm(x)));}
  const third=get("third_source_r1"),oldThird=get("third_source_r0");
  const counter=get("counter_source_r1"),oldCounter=get("counter_source_r0");
  const ta=get("third_audit"),ca=get("counter_audit"),raw=get("raw_source"),foundation=get("foundation");
  group("complete_direct_body_bindings",()=>{
    const detail=input.direct_bodies.map(w=>({role:w.role,pass:id(w.body).computed_git_blob===w.record.computed_git_blob}));
    const expected=input.selected;
    const pinned=[["third_source_r1",expected.third_source],["counter_source_r1",expected.counter_source],["third_audit",expected.third_audit],["counter_audit",expected.counter_audit]].map(([role,sha])=>({role,pass:bodies[role].record.computed_git_blob===sha}));
    return{pass:detail.every(x=>x.pass)&&pinned.every(x=>x.pass),detail:{body_count:detail.length,identities:detail,selected:pinned}};
  });
  group("all_complete_public_types_and_imported_applications",()=>{
    const specs=[
      [third,oldThird,examples(ta)[0],"physical010_ten_nine_third_profiles",10,"physical010_ten_nine_third_profiles u L hu hL hu0 hcU hcV hcR hG0 hG1"],
      [third,oldThird,examples(ta)[1],"third_profile_bounds",8,"third_profile_bounds a y z w b e j hP"],
      [counter,oldCounter,examples(ca)[0],"actual_raw010_ten_nine_counterexample",0,"actual_raw010_ten_nine_counterexample"],
      [counter,oldCounter,examples(ca)[1],"sample_numeric_steps",0,"sample_numeric_steps"]
    ];
    const detail=specs.map(([s,o,a,n,k,term])=>({name:n,arity:arity(header(s,n)),expected:k,header_unchanged:header(s,n)===header(o,n),complete_audit:norm(header(s,n))===norm(a.type),ordered_application:norm(a.term)===term}));
    return{pass:detail.every(x=>x.arity===x.expected&&x.header_unchanged&&x.complete_audit&&x.ordered_application),detail};
  });
  group("entire_raw010_result_and_same_ordered_calls",()=>{
    const h=header(third,"physical010_ten_nine_third_profiles");
    const r=header(raw,"physical010_second_profiles");
    const from=h.indexOf("(v 0 = 14"),to=h.indexOf("\n    ThirdProfiles",from);
    const retained=h.slice(from+1,to).replace(/\) ∧\s*$/,"");
    const parent=r.slice(r.indexOf("v 0 = 14"));
    const calls=[
      "physical010_second_profiles u L hu (by omega) hu0 hcU hcV hcR (Or.inl hG0)",
      "ten_nine_profile (u 1) (v 1) (r 1) (g 0) (g 1) (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) hP hG0 hG1",
      "have hRetained := hBase",
      "exact ⟨hRetained, hu.2.2.1 2 (by omega), hb, he, hj, huBackEq', hvBackEq', hrBackEq', hv2eq', hr2eq', hg2eq'⟩"
    ];
    return{pass:from>=0&&to>from&&norm(retained)===norm(parent)&&hasAll(third,calls),detail:{entire_parent:norm(retained)===norm(parent),ordered_calls:hasAll(third,calls),minimum_width:h.includes("(hL : 3 ≤ L)")}};
  });
  group("foundation_contracts_actual_widths_and_inward_indexes",()=>{
    const contracts=[
      "theorem folded_carry_transition (q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
      "theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat) (hi0 : 0 < i) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 1) : nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)",
      "theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0) : nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)"
    ];
    const joins=[
      "simpa only [nextWidth, hcU, if_true] using admissible_next u L hu",
      "simpa only [nextWidth, hcV, Nat.one_ne_zero, if_false] using admissible_next v L hv",
      "have hvLow2 : carry v 2 = 1 := hvLow2eq.trans hvLow2quot",
      "have hvBack1 : carry v (L - 1) = 0 := hvBack1eq.trans hvBack1quot",
      "have hrLow2 : carry r 2 = 0 := hrLow2eq.trans hrLow2quot",
      "show L - 1 - 2 = L - 3 by omega",
      "show L + 1 - 2 = L - 1 by omega",
      "show L - 2 + 1 = L - 1 by omega",
      "(carry u (L - 3)) (carry v (L - 3)) (carry r (L - 2))"
    ];
    return{pass:hasAll(foundation,contracts)&&hasAll(third,joins),detail:{exact_provider_contracts:hasAll(foundation,contracts),same_width_index_joins:hasAll(third,joins),boundary:"L=3 retained; manual index review complete"}};
  });
  group("complete_scalar_ports_balances_and_two_phases",()=>{
    const required=[
      "a ≤ 18 ∧ b ≤ 1 ∧ e ≤ 1 ∧ j ≤ 1",
      "1 = (a + b) / 10","0 = (y + e) / 10","1 = (z + j) / 10",
      "y + 10 * (a / 10 + 1) = 2 * a + b",
      "z + 10 * ((y + 1) / 10) = y + 10",
      "w + 10 * (z / 10 + 1) = 2 * z + j",
      "9 ≤ a ∧ a ≤ 14 ∧ w ≤ 17",
      "((a = 9 ∨ a = 14) ∧ b = 1 ∧ y = 9 ∧ z = 9 ∧ w = 9 ∧ e = 0 ∧ j = 1)",
      "(10 ≤ a ∧ a ≤ 14 ∧ y ≤ 8 ∧ y + 20 = 2 * a + b ∧ z = y + 10 ∧ w = 2 * y + j)",
      "have huLow3 : carry u 3 = u 2 / 10",
      "have hvLow3 : carry v 3 = (v 2 + 1) / 10",
      "have hrLow3 : carry r 3 = r 2 / 10"
    ];
    return{pass:hasAll(third,required),detail:{all_required_clauses:hasAll(third,required),mathematics:"Independent manual arithmetic review; no scalar enumeration"}};
  });
  group("ten_position_proof_repair_and_literal_preservation",()=>{
    const r=JSON.parse(get("repair"));let t=r.first_third_body,c=r.first_counter_body;const detail=[];
    for(const ch of r.changes){
      const isThird=ch.label.startsWith("third_");const before=isThird?t:c;
      const pos=occurrences(before,ch.from);const after=before.split(ch.from).join(ch.to);
      const good=same(pos,ch.positions)&&pos.length===ch.occurrences&&id(before).computed_git_blob===ch.before.computed_git_blob&&id(after).computed_git_blob===ch.after.computed_git_blob;
      detail.push({label:ch.label,positions:pos.length,pass:good});
      if(isThird)t=after;else c=after;
    }
    const physicalPrefix=third.slice(0,third.indexOf("theorem third_profile_bounds"));
    const oldPhysicalPrefix=oldThird.slice(0,oldThird.indexOf("theorem third_profile_bounds"));
    const samples=counter.slice(0,counter.indexOf("private theorem sample_canonical"));
    const oldSamples=oldCounter.slice(0,oldCounter.indexOf("private theorem sample_canonical"));
    const tail=counter.slice(counter.indexOf("theorem sample_numeric_steps"));
    const oldTail=oldCounter.slice(oldCounter.indexOf("theorem sample_numeric_steps"));
    return{pass:detail.every(x=>x.pass)&&detail.reduce((n,x)=>n+x.positions,0)===10&&t===third&&c===counter&&r.repaired_third_body===third&&r.repaired_counter_body===counter&&physicalPrefix===oldPhysicalPrefix&&samples===oldSamples&&tail===oldTail,detail:{stages:detail,positions:detail.reduce((n,x)=>n+x.positions,0),selected_exact:t===third&&c===counter,physical_theorem_unchanged:physicalPrefix===oldPhysicalPrefix,sample_data_unchanged:samples===oldSamples,numeric_step_declaration_unchanged:tail===oldTail}};
  });
  group("literal_counterexample_scope_and_explicit_index_proofs",()=>{
    const required=[
      "def sampleDigits : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 2 | 4 => 6 | _ => 0",
      "def sampleU : Nat → Nat | 0 => 7 | 1 => 4 | 2 => 10 | 3 => 4 | 4 => 7 | _ => 0",
      "def sampleV : Nat → Nat := nextColumns sampleU 5",
      "def sampleR : Nat → Nat := nextColumns sampleV 5",
      "def sampleG : Nat → Nat := nextColumns sampleR 6",
      "Canonical 62521 sampleDigits 5",
      "sampleG 0 = 10 ∧ sampleG 1 = 9 ∧ sampleG 2 = 1",
      "step 62521 = 75047 ∧ step 75047 = 149104 ∧ step 149104 = 551045",
      "have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega",
      "· intro i hi he"
    ];
    return{pass:hasAll(counter,required)&&occurrences(counter,"have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega").length===5,detail:{literal_clauses:hasAll(counter,required),bounded_index_splits:5,numerical_evaluation:0,scope:"Fixed positive seed62521, not196reachability"}};
  });
  group("imports_resolved_tactic_vocabulary_and_axiom_queries",()=>{
    const ti=[...third.matchAll(/^import (.*)$/gm)].map(m=>m[1]);
    const ci=[...counter.matchAll(/^import (.*)$/gm)].map(m=>m[1]);
    const fi=[...foundation.matchAll(/^import (.*)$/gm)].map(m=>m[1]);
    const noBad=![third,counter].some(s=>/\b(norm_num|interval_cases|by_contra|sorry|admit|native_decide|run_tac)\b/.test(s)||/^\s*axiom\b/m.test(s));
    const queries=["physical010_ten_nine_third_profiles","third_profile_bounds"].every(n=>third.includes("#print axioms "+n)&&ta.includes("#print axioms "+n))&&["actual_raw010_ten_nine_counterexample","sample_numeric_steps"].every(n=>counter.includes("#print axioms "+n)&&ca.includes("#print axioms "+n));
    return{pass:same(ti,["P196.Direct196Nongrowth.Earlier010SecondColumn"])&&same(ci,["P196.Foundations.LychrelDigitSums"])&&same(fi,["Std"])&&noBad&&queries,detail:{third_imports:ti,counter_imports:ci,foundation_imports:fi,unsupported_or_unchecked_constructs:!noBad,all_queries:queries,native_axiom_result:"PENDING"}};
  });
  group("author_failure_correction_and_single_review_scope_preserved",()=>{
    const h=JSON.parse(get("author_history_r0")),a=JSON.parse(get("author_checks_r0")),b=JSON.parse(get("author_checks_r1")),ix=JSON.parse(get("author_index_r1")),m=JSON.parse(get("manual"));
    const exact=ix.selected.third_source.computed_git_blob===input.selected.third_source&&ix.selected.counterexample_source.computed_git_blob===input.selected.counter_source;
    const counts=a.passed===9&&a.failed===0&&a.literal_non196_step_evaluations===3&&b.passed===4&&b.failed===0;
    const history=h.proposal.seq===15401&&h.correction.seq===15431&&h.first_sources.seq===15539&&h.status==="FAILED_RAW_EXCLUSION_REPLACED_BY_NECESSARY_PROFILE_AND_COUNTEREXAMPLE";
    return{pass:exact&&counts&&history&&m.topic_count===17&&input.constraints.independent_invocations_planned===1,detail:{selected_current_index:exact,original_author_9_pass_retained:counts,prior_failed_exclusion_and_correction:history,manual_topics:m.topic_count,author_or_fixture_replay:0,independent_planned:1}};
  });
  return{schema:"p196.010-third-independent-comparison.v1",status:groups.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"FAIL_SOURCE_OBSERVATION",groups,passed:groups.filter(x=>x.pass).length,failed:groups.filter(x=>!x.pass).length,invocation:1,native:0,lean:0,provider_replay:0,author_replay:0,numeric_fixture_evaluation:0,inverse_rank_model:0,qualification:"Bounded literal source/API comparison plus separately recorded manual review; not Lean/native verification."};
}