"use strict";
function compareEarlier001IncomingPhases437(I,U) {
  const checks=[];
  const B=r=>{const sha=I.roles[r],w=I.pool[sha];if(!w||typeof w.body!=="string")throw Error("missing whole role "+r);return w.body;};
  const J=r=>JSON.parse(B(r));
  const norm=s=>s.replace(/\s+/g," ").trim();
  const obs=(id,f,detail)=>{try{const ok=!!f();checks.push({id,status:ok?"PASS":"FAIL",detail});}catch(e){checks.push({id,status:"ERROR",detail,error:String(e)});}};
  const S=B("core_source"),A=B("core_audit"),T=B("actual_source"),TA=B("actual_audit");
  const C=J("construction").core,AC=J("construction").actual,M=J("map"),V=J("inverse");
  function binders(header){
    const name=/^theorem\s+\S+/.exec(header);if(!name)throw Error("missing theorem name");
    let i=name[0].length, names=[];
    while(i<header.length){
      while(/\s/.test(header[i]||"")&&i<header.length)i++;
      if(i>=header.length||header[i]===":")break;
      if(header[i]!=="(")throw Error("unexpected binder at "+i);
      const start=++i;let depth=1;
      while(i<header.length&&depth){if(header[i]==="(")depth++;if(header[i]===")")depth--;if(depth)i++;}
      if(depth)throw Error("unclosed binder");
      const group=header.slice(start,i),colon=group.indexOf(":");if(colon<0)throw Error("binder without type");
      names.push(...group.slice(0,colon).trim().split(/\s+/));i++;
    }
    return names;
  }
  obs("whole-direct-body-identities",()=>Object.entries(I.pool).every(([sha,w])=>{
    const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
    return r.computed_git_blob===sha && r.bytes===w.record.bytes && r.sha256===w.record.sha256;
  }),"Authenticate all complete direct bodies once; no ancestor proof or checker is run.");
  obs("selected-pairs",()=>I.selected.every(x=>I.roles[x.role]===x.record.computed_git_blob)&&
    I.roles.core_source==="1ff89a8fef4af2b4adfaa8b27440e35e77add43f"&&
    I.roles.core_audit==="19bf42b353bee89e102e4f70c0b1b47795690abe"&&
    I.roles.actual_source==="276ce4b9d494a63aab5ea48e27321b4740b9f4e0"&&
    I.roles.actual_audit==="a33e63638038d1b8305666fc2f826fcd053ba4cb",
    "Both first source/audit pairs remain exact.");
  obs("six-core-full-types-and-audits",()=>C.declarations.every(d=>{
    const [name,header,proof,args,arity]=d;
    const names=binders(header);
    const ex=header.replace("theorem "+name,"example");
    return names.length===arity && names.join(" ")===args &&
      norm(S).includes(norm(header+" := by\n"+proof)) &&
      norm(A).includes(norm(ex+" := by\n  exact P196.Direct196Nongrowth.Earlier001IncomingPhases."+name+" "+args)) &&
      A.includes("#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases."+name);
  }),"Complete arities9/3/5/7/11/13, all imported operands and whole conclusions.");
  obs("actual-full16-type-and-audit",()=>{
    const header=AC.header+" :\n"+AC.result, name="actual196001_nine_nine_incoming_phases";
    return binders(header).join(" ")===AC.public_args && binders(header).length===16 &&
      norm(T).includes(norm(header+" := by\n"+AC.proof)) &&
      norm(TA).includes(norm(header.replace("theorem "+name,"example")+" := by\n  exact P196.Direct196Nongrowth.Earlier001ActualIncomingPhases."+name+" "+AC.public_args)) &&
      TA.includes("#print axioms P196.Direct196Nongrowth.Earlier001ActualIncomingPhases."+name);
  },"Full16 supplied-row attachment and complete imported audit.");
  obs("literal-offset-helper-copies",()=>C.copied_declarations.length===2&&C.copied_declarations.every(d=>B("offset_source").includes(d)&&S.includes(d)),
    "Exact back_equation and growth_identity bytes, no duplicate offset proof.");
  obs("literal-actual-iteration-copy",()=>B("old_actual_source").includes(AC.literal_iterPairs)&&T.includes(AC.literal_iterPairs),
    "Exact iterPairs001 transport helper.");
  obs("exact-full14-offset-call",()=>norm(S).includes(norm("GrowingMatchedOffset.physical_matched_growing_offset q N 1 k 2 1 hq ⟨by decide, hOne⟩ hGrow"))&&
    S.includes("h1 ⟨by decide, by decide⟩")&&S.includes("backCarry, Nat.reduceSub, Nat.sub_zero")&&
    M.offset_call.ordered_arguments.length===14&&M.offset_call.offset_range.includes("1..8")&&
    (S.match(/GrowingMatchedOffset\.physical_matched_growing_offset/g)||[]).length===1,
    "Same q,N; index1, base k, positive offset2, phase1; all14 inputs.");
  obs("four-new-scalar-inlets",()=>["scalar_outer","scalar_third_bound","scalar_seven_zero","scalar_seven_one"].every(n=>S.includes("private theorem "+n))&&
    (S.match(/\(ha : a ≤ 18\) \(hc : c ≤ 1\) \(hb : b ≤ 1\)/g)||[]).length===3&&
    S.includes("(hd : d ≤ 9) (hb : b ≤ 1) (hr : r ≤ 1)")&&
    S.includes("(he : x + 10*b = d + (2+9*b) + r)")&&
    S.includes("(he : 7 + 10*(c+1) = 2*a+b)"),
    "All coefficient/carry bounds are explicit; scalar statements manually assessed, not enumerated.");
  obs("raw-domain-and-277-ports",()=>S.includes("(hN : 3 ≤ N)")&&S.includes("input_width_ge_four q N 1 3 13")&&
    S.includes("even_no_overflow_inverse q N 0 1")&&S.includes("have hRef1 : 0 = (q 1 + carry q (N-2))/10")&&
    S.includes("have hRef2 : 1 = (q 2 + carry q (N-3))/10")&&
    S.includes("(carry_bounded q N hq.2.2.1 3 hN)"),
    "Raw index2 room and both reflected incoming ports retained.");
  obs("canonical-clock-and-active-map",()=>S.includes("t-1+1 = t")&&
    S.includes("← LychrelCertificates.orbit_add, one_clock t ht")&&
    S.includes("canonical_columns_agree")&&S.includes("(hm i hi').symm.trans (hSame i hi')")&&
    S.includes("numeric_after_one_no_one_three_thirteen n (t-1) hn hClock.2 a N ha hPrev"),
    "Exact t-1/t time and entire active map; U277 uses predecessor age>=1.");
  obs("phase-public-inlets",()=>{
    const grow=C.declarations.find(d=>d[0]==="canonical_two_seven_seven_incoming_growth")[1];
    const ng=C.declarations.find(d=>d[0]==="canonical_two_four_high_incoming_nongrowth")[1];
    return grow.includes("(ht : 2 ≤ t)")&&ng.includes("(ht : 1 ≤ t)")&&
      grow.includes("L = N+1")&&ng.includes("L = N")&&
      grow.includes("∀ i, i < L")&&ng.includes("∀ i, i < L");
  },"Incoming phase only; both supplied canonical rows and exact widths retained.");
  obs("whole-parent-and-third-retention",()=>T.includes(AC.donor_actual_type)&&
    AC.raw_nine_type===AC.donor_raw_nine_type.replace(/\bg\b/g,"gRaw")&&T.includes(AC.raw_nine_type)&&
    B("old_actual_source").includes(AC.donor_actual_type)&&B("old_third_source").includes(AC.donor_raw_nine_type),
    "Whole parent types, with only bound g→gRaw alpha-renaming in the physical result.");
  obs("actual-single-supplier-calls",()=>(T.match(/Earlier001Actual196\.actual196001_second_profiles/g)||[]).length===1&&
    (T.match(/Earlier001NineThirdColumn\.physical001_nine_nine_third_profiles/g)||[]).length===1&&
    (T.match(/obtain ⟨a, N, ha⟩ := canonical_exists/g)||[]).length===1&&
    T.includes("196 (T-6) (by decide) hClock.2.1 a p N L haPrev hp")&&
    T.includes("196 (T-6) (by decide) hClock.2.2.1 a p N L haPrev hp"),
    "One old actual call, one full11 physical call, one shared predecessor for both phase applications.");
  obs("actual-age-width-and-G-map",()=>T.includes("(hT : 8 ≤ T)")&&
    T.includes("(hL : 3 ≤ L)")&&T.includes("(T-6)-1 = T-7 ∧ T-7+1 = T-6")&&
    T.includes("have hGMap : ∀ i, i < W")&&T.includes("hRaw0 hRaw1 hRaw2")&&
    T.includes("refine ⟨hOld, hThird, ?_⟩"),
    "Explicit age2 at U(T−6); exact W=L+1 supplies G indices0,1,2.");
  obs("four-U-branches-and-free249",()=>["u 1=4 ∧ u 2=9","u 1=4 ∧ u 2=14","u 1=4 ∧ u 2=17","u 1=7 ∧ u 2=7"].every(s=>T.includes(s))&&
    AC.phase_result.includes("u 1 = 7 ∧ u 2 = 7")&&
    AC.phase_result.includes("u 1 = 4 ∧ (u 2 = 14 ∨ u 2 = 17)")&&
    !AC.phase_result.includes("u 2 = 9"),
    "All four prior cases remain; no mode assertion for U249.");
  obs("complete-four-file-inverse",()=>V.pairs.length===4&&V.stages.length===4&&V.positions.length===4&&V.bodies.length===5&&
    V.pairs.every(pair=>{
      const before=V.bodies.find(w=>w.record.computed_git_blob===pair.before.computed_git_blob);
      const after=V.bodies.find(w=>w.record.computed_git_blob===pair.after.computed_git_blob);
      const e=pair.edits[0];
      return before&&after&&before.body===""&&e.offset===0&&e.before===""&&e.after===after.body&&
        before.body.slice(0,e.offset)+e.after+before.body.slice(e.offset+e.before.length)===after.body&&
        after.body.slice(0,e.offset)+e.before+after.body.slice(e.offset+e.after.length)===before.body;
    }),"Complete text creation/reversal only; 4/4/4/5 with all bodies.");
  obs("public-solver-and-forbidden-proof-scan",()=>{
    const proofs=C.declarations.map(d=>d[2]).concat(AC.proof);
    const clean=(S+"\n"+T).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    return proofs.every(x=>!/\bomega\b|\bby_contra\b/.test(x))&&!/\bsorry\b|\badmit\b|\baxiom\s+\w|\bunsafe\b|\bnative_decide\b/.test(clean);
  },"Public compositions solver-free; private bounded arithmetic only; no native execution.");
  obs("qualified-provider-joins",()=>I.roles.offset_source==="915632d984e9d9d1b0cc9ec3d93acb56a58064be"&&
    J("third_peer_index").selected.source.computed_git_blob===I.roles.old_third_source&&
    J("actual_peer_index").selected.source.computed_git_blob===I.roles.old_actual_source&&
    J("raw001_native_result").source_git_blob===I.roles.raw001_native_source&&
    I.dependency_qualification.new_sources.includes("uncompiled"),
    "Exact prior source-peer/native joins; the new two modules remain source-only.");
  return {schema:"p196.earlier001.incoming-phase.author-checks.v1",
    status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",
    comparison_invocations:1,counts:{total:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status!=="PASS").length},
    checks,selected:I.selected,body_count:I.complete_body_count,
    native:0,model_enumeration:0,inverse_rank_replay:0,author_provider_replay:0,
    qualification:"Bounded source/data/API comparison plus separately recorded manual proof review; not Lean compilation."};
}
