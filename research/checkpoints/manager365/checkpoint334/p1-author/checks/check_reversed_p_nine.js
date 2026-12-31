function checkReversedPNine(H,E,R,X,F,I,M) {
  const checks=[];
  const compact=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>500?{identity:H.ident(s),representation:typeof v==="string"?"UTF8_TEXT":"JSON"}:v;};
  const check=(name,pass,details=null)=>checks.push({name,pass:Boolean(pass),details});
  const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b),{actual:compact(a),expected:compact(b)});
  for(const[k,v]of Object.entries(M.inputs))eq("input identity "+k,H.ident(I[k]),v.identity);
  const api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
  const src=I.SOURCE,masked=R.maskLeanPreservingLength(src);
  eq("selected source",api.selected.source,H.ident(src));
  eq("selected public",api.selected.public,H.ident(I.PUBLIC));
  eq("selected full",api.selected.full,H.ident(I.FULL));
  eq("one exact direct project import",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedHFourTransport"]);
  eq("source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no new admitted axiom or placeholder",!/(^|\n)\s*(axiom|sorry)\b|\badmit\b/.test(masked));
  check("no unavailable by_contra or Nat.find",! /\bby_contra\b|\bNat\.find(?:_spec|_min')?\b/.test(masked));
  check("no new actual predecessor supplier",! /previous_columns|canonical_step_digits|actual_two_fourteen/.test(masked));
  eq("public query count",api.public.length,11);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),154);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,7);
  eq("private declaration count",api.private.length,17);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,11);eq("parent full assertion count",old.length,332);eq("full assertion count",full.length,343);
  eq("public exact query inventory",pq,api.public.map(d=>d.qualified));eq("whole full query inventory",fq,api.full_query_inventory);
  for(let i=0;i<old.length;i++){eq("inherited literal assertion "+i,full[i],old[i]);eq("inherited exact axiom request "+i,fq[i],oq[i]);}
  for(let i=0;i<api.public.length;i++){
    const d=api.public[i],a=E.apiDecl(src,d.name);
    for(const k of["header","binders","type","args","arity","body","declaration","qualified"])eq("public "+d.name+" "+k,a[k],d[k]);
    eq("public exact full application "+d.name,pub[i],E.publicExample(a));
    eq("full appended application "+d.name,full[old.length+i],pub[i]);
    eq("full appended axiom request "+d.name,fq[old.length+i],d.qualified);
  }
  for(const d of api.private){const a=E.apiDecl(src,d.name);for(const k of["header","binders","type","args","arity","body","declaration"])eq("private "+d.name+" "+k,a[k],d[k]);}
  for(const d of api.used_public){const a=E.apiDecl(I[d.input],d.name);eq("owner identity "+d.name,H.ident(I[d.input]),d.source_identity);for(const k of["header","binders","type","args","arity","body","declaration","qualified"])eq("used owner "+d.name+" "+k,a[k],d[k]);check("full imported query "+d.name,fq.includes(d.qualified));}
  for(const d of api.copied_private){eq("literal private donor "+d.name,E.decl(src,d.name),E.decl(I[d.input],d.name));eq("exact private donor record "+d.name,d.declaration,E.decl(I[d.input],d.name));eq("private donor source "+d.name,d.owner,H.ident(I[d.input]));}
  for(const d of api.primitive_used){const a=E.apiDecl(I[d.input],d.name);eq("primitive owner identity "+d.name,H.ident(I[d.input]),d.source_identity);for(const k of["header","binders","type","args","arity","body","declaration","qualified"])eq("primitive "+d.name+" "+k,a[k],d[k]);check("full primitive query "+d.name,fq.includes(d.qualified));}

  eq("full audit forward inverse",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
  eq("full audit backward inverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
  eq("initial source creation",inv.initial_source_creation.added_body,I.ONE_STEP);
  eq("initial source identity",inv.initial_source_creation.after_identity,H.ident(I.ONE_STEP));
  const sx=inv.source_extension,end=sx.before_end;
  check("one-step exact final end",I.ONE_STEP.endsWith(end));
  check("selected exact final end",src.endsWith(end));
  eq("source additive forward",I.ONE_STEP.slice(0,-end.length)+sx.added_body+end,src);
  eq("source additive inverse",src.slice(0,src.length-end.length-sx.added_body.length)+end,I.ONE_STEP);
  eq("source additive before",sx.before_identity,H.ident(I.ONE_STEP));
  eq("source additive after",sx.after_identity,H.ident(src));
  eq("new full public creation",inv.public_audit_creation.added_body,I.PUBLIC);
  for(const d of inv.unchanged_one_step_public){
    eq("unchanged first source declaration "+d.name,E.decl(I.ONE_STEP,d.name),d.declaration);
    eq("unchanged selected declaration "+d.name,E.decl(src,d.name),d.declaration);
  }
  const ad=inv.one_adapter;let fwd=ad.before;for(const[a,b]of ad.edits)fwd=fwd.replaceAll(a,b);
  let rev=ad.after;for(const[a,b]of [...ad.edits].reverse())rev=rev.replaceAll(b,a);
  eq("private adapter full forward",fwd,ad.after);eq("private adapter full inverse",rev,ad.before);
  eq("private adapter original body",ad.before,E.decl(I.PARENT,"h4_reversed_p_step"));
  eq("private adapter selected body",ad.after,E.decl(src,"reversed_p_one_step"));
  eq("private adapter owner",ad.owner,H.ident(I.PARENT).git_blob);
  eq("private adapter exact edit count",ad.edits.length,3);
  eq("API adapter same complete record",api.adapted_private,ad);
  eq("private copy count",api.copied_private.length,12);
  const uniform=E.apiDecl(src,"reversed_p_to_existing_exit");
  const oldUniform=E.apiDecl(I.H_CHANGED,"reversed_h_to_existing_exit");
  eq("original22 binder transport",uniform.binders,oldUniform.binders.replaceAll("ReversedHNineAt","ReversedPNineAt"));
  eq("uniform22 arguments",uniform.arity,22);
  eq("inverse binder before",inv.uniform_binder_transport.before,oldUniform.binders);
  eq("inverse binder after",inv.uniform_binder_transport.after,uniform.binders);
  eq("uniform template full donor",api.uniform_template.declaration,oldUniform.declaration);
  eq("uniform template owner",api.uniform_template.owner,H.ident(I.H_CHANGED));
  eq("ordered complete public supply",supply.public_arguments,api.public.map(d=>({name:d.name,binders:d.binders,args:d.args,arity:d.arity,type:d.type})));
  for(const d of api.public.filter(d=>d.kind==="def")){
    const r=supply.new_predicate_fields.find(x=>x.name===d.name);
    eq("supply complete body "+d.name,r.body,d.body);eq("supply bound variables "+d.name,r.binders,d.binders);
    eq("supply whole scoped field "+d.name,r.fields,[{scope:"ENTIRE_DEFINITION_WITH_ALL_QUANTIFIERS",text:d.body}]);
  }
  eq("supply exact H4 state body",supply.source_state.body,E.apiDecl(I.PARENT,"H4NineAt").body);
  eq("supply exact physical cells body",supply.actual_cells.body,E.apiDecl(I.PARENT,"H4CellsAt").body);
  eq("supply exact physical adapter",supply.actual_cells.physical_adapter,E.decl(src,"physical_cells"));
  for(const[n,k]of[["ReversedPNineAt","state"],["ReversedPStepData","step"],["ReversedPWalk","walk"],["ReversedPExitData","exit"]])
    eq("supply uniform bound "+k,supply.uniform_contract[k],E.apiDecl(src,n).body);
  eq("supply actual departure",supply.residual.body,E.apiDecl(src,"ReversedPDepartureAt").body);
  eq("supply one same exit",supply.original_exit.selection_calls,0);
  const peer=JSON.parse(I.PARENT_PEER_DECISION),receipt=JSON.parse(I.PARENT_PEER_RECEIPT);
  eq("parent peer exact source",peer.selected.SOURCE,H.ident(I.PARENT));
  eq("parent peer exact full",peer.selected.FULL,H.ident(I.PARENT_FULL));
  eq("parent peer exact API",peer.selected.API,H.ident(I.PARENT_API));
  eq("parent peer source status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("parent peer receipt decision",receipt.decision,H.ident(I.PARENT_PEER_DECISION));
  eq("parent dependency decision",api.direct_imports[0].independent_decision,H.ident(I.PARENT_PEER_DECISION).git_blob);
  eq("parent dependency receipt",api.direct_imports[0].independent_receipt,H.ident(I.PARENT_PEER_RECEIPT).git_blob);
  eq("parent construction-time label retained",api.direct_imports[0].construction_time_independent_review,"FENCE_BINDING_REVIEW_PENDING_FINAL_AT_CONSTRUCTION");
  const physical=E.apiDecl(src,"physical_cells"),next=E.apiDecl(src,"next_at");
  const eight=E.apiDecl(src,"reversed_p_eight_step"),one=E.apiDecl(src,"reversed_p_one_step");
  const scalar=E.apiDecl(src,"zero_one_one_zero_guarded"),range=E.apiDecl(src,"eight_growth_range");
  const lower=E.apiDecl(src,"four_growth_lower"),upper=E.apiDecl(src,"one_zero_zero_zero_small");
  const state=E.apiDecl(src,"ReversedPNineAt"),low=E.apiDecl(src,"ReversedPLowAt"),depart=E.apiDecl(src,"ReversedPDepartureAt");
  const stepData=E.apiDecl(src,"ReversedPStepData"),walk=E.apiDecl(src,"ReversedPWalk"),exit=E.apiDecl(src,"ReversedPExitData");
  const step=E.apiDecl(src,"reversed_p_step"),entry=E.apiDecl(src,"reversed_p_eight_to_existing_exit"),eightLow=E.apiDecl(src,"ReversedPEightLowAt");
  check("physical genuine UV supplier",physical.body.includes("true_uv_at W u v q i hu hv cu cv uv vq room"));
  for(const s of["actual_growing_cell W q i aq qend positive room","actual_ng_cell P h i ah hend","actual_ng_cell P p i ap pend","rw [qh i (by omega)] at qc","rw [hp i (by omega)] at hc","rw [pg i (by omega)] at pc"])
    check("actual same map "+s,physical.body.includes(s));
  check("room before next actual map",next.body.indexOf("have nextRoom : i + 1 < W")<next.body.indexOf("physical_cells W P q h p g u v (i + 1)"));
  check("current9 versus supplied low",next.body.includes("have g9 : g i = 9")&&next.body.includes("have exitSmall : g j ≤ 4"));
  check("full SourceGuard used",next.body.includes("nine_band_step P g i ag gend guard"));
  check("original before identifies low",next.body.includes("(before (i + 1) (by omega) (by omega)).1.1.1"));
  check("whole original low retained",next.body.includes("by simpa only [same] using exited"));
  check("actual full coupled supplier",next.body.includes("nine_coupled_at P h p g")&&next.body.includes("growing_nine_at W P q h p g"));
  check("eight whole input first",eight.type.startsWith("H4NineAt W P q h p g u v i 8 9 9 0 1 1 0 ∧"));
  for(const s of["(j = i + 1 ∧ ReversedPEightLowAt","(i + 1) 1 9 9 0 1 1 0","(i + 1) 6 14 9 1 1 1 0"])
    check("eight exact result "+s,eight.type.includes(s));
  for(const d of[eight,one]){
    check("same original next "+d.name,d.body.includes("next_at W P q h p g u v i j ctx hu hv cu cv uv vq limit room state.1 exited before"));
    check("true H inlet "+d.name,d.body.includes("rw [hl, hb] at hc"));
    check("true P inlet "+d.name,d.body.includes("rw [pl, pb] at pc"));
  }
  check("scalar complete low",scalar.type.includes("h = 10 ∧ p ≤ 1 ∧ 1 ≤ g ∧ g ≤ 4")&&scalar.type.includes("g = 1 + 2 * p + pb"));
  for(const s of["h = 9 ∧ p = 9","h = 12 ∧ p = 4","h = 14 ∧ p = 9"])check("guarded candidate "+s,scalar.type.includes(s));
  check("scalar actual lower and upper",scalar.body.includes("have hLower : 9 ≤ h")&&scalar.body.includes("have pUpper : p ≤ 9"));
  check("packed eight from true phase",range.body.includes("previous + l = 8 + 10 * outer")&&range.body.includes("packed_growing 8"));
  check("Q9 boundary explicitly split",range.body.includes("rcases parts with small | boundary | high")&&range.body.includes("rcases phase with eight | seventeen <;> omega"));
  check("candidate retained in main proof",eight.body.includes("rcases high with ⟨g9, nine | twelve | fourteen⟩"));
  const cstart=eight.body.indexOf("· rcases twelve");
  const candidate=eight.body.slice(cstart,eight.body.indexOf("· rcases fourteen",cstart));
  check("candidate next strictness before room",candidate.indexOf("obtain ⟨nextStrict, nextBand⟩ := nineAt g9")<candidate.indexOf("have furtherRoom"));
  check("candidate room before further map",candidate.indexOf("have furtherRoom : i + 1 + 1 < W")<candidate.indexOf("have further := physical_cells"));
  check("candidate actual Q4/13",candidate.includes("q (i + 1) = 4 ∨ q (i + 1) = 13"));
  for(const s of["rw [hl1, hb0] at fhc","rw [pl0, pb0] at fpc","nine_band_step P g (i + 1) ag gend guard"])
    check("candidate actual join "+s,candidate.includes(s));
  check("candidate guarded full next domain",candidate.includes("furtherDomain : g (i + 1 + 1) = 9 ∨ g (i + 1 + 1) ≤ 4"));
  check("candidate both physical bounds",candidate.includes("have lower := four_growth_lower")&&candidate.includes("have upper := one_zero_zero_zero_small"));
  check("candidate lower full packed boundary",lower.body.includes("packed_growing 4")&&lower.body.includes("small | boundary | high"));
  check("candidate upper full cells",upper.binders.includes("(hc : Cell h p 1 0 hl hb)")&&upper.binders.includes("(pc : Cell p g 0 0 pl pb)")&&upper.binders.includes("(domain : g = 9 ∨ g ≤ 4)"));
  check("candidate upper exact conclusion",upper.type==="h ≤ 1");
  check("candidate upper quotient proof",upper.body.includes("have pSmall : p ≤ 4")&&upper.body.includes("by_cases h9 : h = 9"));
  check("eight low full records",eightLow.body.startsWith("GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧"));
  for(const s of["carry h i = 0","carry h (P - i) = 1","carry p i = 1","carry p (P - i) = 0","h i = 10","p i ≤ 1","g i = 1 + 2 * p i + carry p (P - (i + 1))","q i = 2 ∨ q i = 11","q (i - 1) = 8","q (i - 1) = 17"])
    check("eight low exact port "+s,eightLow.body.includes(s));
  check("one state new H9",one.binders.includes("i 1 9 9 0 1 1 0"));
  check("unused currentH not used", (one.body.match(/\b_oldH9\b/g)||[]).length===1);
  for(const s of["packed_one_upper","zero_one_one_zero","one_growth_ten","one_growth_nine"])
    check("one original scalar "+s,one.body.includes(s));
  check("one exact full low",one.type.includes("H4LowAt W P q h p g u v (i + 1) 4"));
  check("one full Q8/17 continuation",one.type.includes("(i + 1) 8 9 9 0 1 1 0"));
  check("one notFlat remains",one.type.includes("¬ FlatNineAt")&&one.body.includes("have ordinaryZero := flat.2.2.2.2.2.1"));
  eq("state exact full modes",state.body,"H4NineAt W P q h p g u v i 1 9 9 0 1 1 0 ∨\n  H4NineAt W P q h p g u v i 8 9 9 0 1 1 0");
  eq("departure exact full mode",depart.body,"H4NineAt W P q h p g u v i 6 14 9 1 1 1 0");
  check("low union retains both",low.body.includes("H4LowAt W P q h p g u v i 4 ∨ ReversedPEightLowAt"));
  check("step full current first",stepData.body.startsWith("ReversedPNineAt W P q h p g u v i ∧"));
  for(const s of["j = i + 1 ∧ ReversedPLowAt","i + 1 < j ∧ ReversedPDepartureAt","i 1 9 9 0 1 1 0 ∧","(i + 1) 8 9 9 0 1 1 0","i 8 9 9 0 1 1 0 ∧","(i + 1) 1 9 9 0 1 1 0"])
    check("step correlated alternative "+s,stepData.body.includes(s));
  eq("one actual one-step call",(step.body.match(/reversed_p_one_step W P/g)||[]).length,1);
  eq("one actual eight-step call",(step.body.match(/reversed_p_eight_step W P/g)||[]).length,1);
  check("walk whole actual state",walk.body==="∀ t, t < count → ReversedPNineAt W P q h p g u v (i + t)");
  check("exit whole original low first",exit.body.startsWith("GrowingCoupledLowExit W P q h p g j ∧"));
  for(const s of["∀ s, i ≤ s → s < j → GrowingCoupledNineAt","∃ count, 0 < count ∧ i + count ≤ j","ReversedPWalk W P q h p g u v i count","ReversedPStepData W P q h p g u v (i + count - 1) j","i + count = j ∧ ReversedPLowAt","i + count < j ∧ ReversedPDepartureAt"])
    check("uniform exact retained field "+s,exit.body.includes(s));
  check("distance measure actual samej",uniform.body.includes("∀ fuel start, start + fuel = j"));
  check("Nat induction used",uniform.body.includes("induction fuel with"));
  check("zero actual same exit contradiction",uniform.body.includes("have same : start = j")&&uniform.body.includes("have low : g j ≤ 4 := exited.1.1.1"));
  check("zero both whole phase projections",uniform.body.includes("exact one.1.1.1.1")&&uniform.body.includes("exact eight.1.1.1.1"));
  check("induction one original step",uniform.body.includes("ctx hu hv cu cv uv vq (by omega) room current exited beforeStart"));
  check("all three induction cases",uniform.body.includes("rcases step.2 with low | departure | continued"));
  eq("two immediate positive counts",(uniform.body.match(/refine ⟨1, by decide, by omega/g)||[]).length,2);
  check("beforeNext from original",uniform.body.includes("exact beforeStart s (by omega) last"));
  check("decreased samej fuel",uniform.body.includes("ih (start + 1) (by omega) nextState beforeNext"));
  check("all actual shift identities",uniform.body.includes("have endIndex : start + (count + 1) = (start + 1) + count")&&uniform.body.includes("have lastIndex : start + (count + 1) - 1 = (start + 1) + count - 1"));
  check("walk retained under shift",uniform.body.includes("have older := walk (t - 1) (by omega)")&&uniform.body.includes("simpa only [index] using older"));
  check("same lastStep retained",uniform.body.includes("simpa only [lastIndex] using lastStep"));
  check("same outcome retained",uniform.body.includes("simpa only [endIndex] using outcome"));
  check("same original exit and before first",uniform.body.includes("refine ⟨state, exited, before, ?_⟩"));
  check("initial distance is j-i",uniform.body.includes("seek (j - i) i (by omega) state before"));
  eq("one residual uniform call",(entry.body.match(/reversed_p_to_existing_exit W P/g)||[]).length,1);
  check("residual full input first",entry.type.startsWith("H4NineAt W P q h p g u v i 8 9 9 0 1 1 0 ∧"));
  check("residual only injects exact state",entry.body.includes("limit room (Or.inr state) exited before")&&entry.body.includes("exact ⟨state, retained.2⟩"));
  check("no new minimum or actual constructor",! /Nat\.find|least_existing_nat|growing_first_low_exit_by_center|Canonical|orbit 196/.test(masked));
  check("no specialized phase conclusion",! /TenCarryPhaseAt|TenPhaseMiddleAt/.test(masked));
  eq("public own namespace",(I.PUBLIC.match(/^open Direct196Nongrowth.TwoEntryReversedPNineTransport$/gm)||[]).length,1);
  eq("full own namespace",(I.FULL.match(/^open Direct196Nongrowth.TwoEntryReversedPNineTransport$/gm)||[]).length,1);
  eq("source exact query inventory",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.source_query_inventory);
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  for(const[k,c]of[["PUBLIC","public"],["PARENT_FULL","parent"],["FULL","full"]])eq("parsed complete inventory "+k,inventory(I[k]),api.counts[c]);
  eq("manual topic count",JSON.parse(I.TOPICS).count,42);
  for(const[k,v]of Object.entries(api.execution))eq("no execution "+k,v,0);
  check("no native readiness",api.scope.native_readiness===false);
  return {schema:"p196.392.reversed-p-nine.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
