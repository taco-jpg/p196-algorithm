function checkBothReversedNine(H,E,R,X,F,I,M) {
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
  eq("one exact direct project import",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedPHighNineReduction"]);
  eq("source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no new admitted axiom or placeholder",!/(^|\n)\s*(axiom|sorry)\b|\badmit\b/.test(masked));
  check("no unavailable by_contra or Nat.find",! /\bby_contra\b|\bNat\.find(?:_spec|_min')?\b/.test(masked));
  check("no new actual predecessor supplier",! /previous_columns|canonical_step_digits|actual_two_fourteen/.test(masked));
  eq("public query count",api.public.length,12);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),176);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,7);
  eq("private declaration count",api.private.length,15);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,12);eq("parent full assertion count",old.length,347);eq("full assertion count",full.length,359);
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


  eq("new source creation",inv.source_creation.added_body,src);
  eq("new source identity",inv.source_creation.after_identity,H.ident(src));
  eq("new public creation",inv.public_audit_creation.added_body,I.PUBLIC);
  eq("full additive forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
  eq("full exact inverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
  for(const[k,input]of[["source","PARENT"],["public","PARENT_PUBLIC"],["full","PARENT_FULL"],["API","PARENT_API"]])
    eq("unchanged parent "+k,inv.unchanged_parent[k],H.ident(I[input]));
  eq("literal private donor count",api.copied_private.length,11);
  eq("source query inventory",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.source_query_inventory);
  const one=E.apiDecl(src,"both_reversed_one_step"),eight=E.apiDecl(src,"both_reversed_eight_step");
  const step=E.apiDecl(src,"both_reversed_step"),transport=E.apiDecl(src,"both_reversed_to_existing_exit");
  const wrapper=E.apiDecl(src,"both_reversed_one_to_existing_exit"),parentStep=E.apiDecl(I.PARENT,"reversed_p_high_nine_step");
  const low=E.apiDecl(src,"BothReversedLowAt"),oneFour=E.apiDecl(src,"BothReversedOneFourAt");
  const nine=E.apiDecl(src,"BothReversedNineAt"),departure=E.apiDecl(src,"BothReversedDepartureAt");
  const stepData=E.apiDecl(src,"BothReversedStepData"),walk=E.apiDecl(src,"BothReversedWalk"),exitData=E.apiDecl(src,"BothReversedExitData");
  eq("one literal22 inputs",one.binders,parentStep.binders.replace("i 8 14 9 1 0 1 0","i 1 9 9 1 0 1 0"));
  eq("eight literal22 inputs",eight.binders,parentStep.binders.replace("i 8 14 9 1 0 1 0","i 8 9 9 1 0 1 0"));
  eq("all complete public arguments",supply.public_arguments,api.public.map(d=>({name:d.name,binders:d.binders,args:d.args,arity:d.arity,type:d.type})));
  eq("one binder supply before",supply.one_step_bindings.before,parentStep.binders);
  eq("one binder supply after",supply.one_step_bindings.after,one.binders);
  eq("new whole predicate count",supply.new_predicate_fields.length,7);
  for(const d of api.public.filter(x=>x.kind==="def")){
    const row=supply.new_predicate_fields.find(x=>x.name===d.name);
    eq("scoped whole definition "+d.name,row.body,d.body);eq("whole definition binder "+d.name,row.binders,d.binders);
    eq("whole scoped field "+d.name,row.fields,[{scope:"ENTIRE_BOUND_DEFINITION",text:d.body}]);
  }
  const parentAPI=JSON.parse(I.PARENT_API),parentDecision=JSON.parse(I.PARENT_DECISION),parentReceipt=JSON.parse(I.PARENT_RECEIPT);
  for(const[k,input]of[["source","PARENT"],["public","PARENT_PUBLIC"],["full","PARENT_FULL"]]){
    eq("parent API selected "+k,parentAPI.selected[k],H.ident(I[input]));
    eq("parent receipt selected "+k,parentReceipt.selected[k],H.ident(I[input]));
  }
  eq("parent decision selected source",parentDecision.selected.source,H.ident(I.PARENT));
  eq("parent receipt decision",parentReceipt.decision,H.ident(I.PARENT_DECISION));
  eq("parent uncompiled",parentAPI.status,"SOURCE_ONLY_UNCOMPILED");
  eq("pending parent peer at construction",api.direct_imports[0].independent_review,"ROOT_PENDING_AT_CONSTRUCTION");
  const ed=inv.eight_proof_delta;
  eq("eight donor whole declaration",ed.before,E.decl(I.PARENT,"reversed_p_high_nine_step"));
  eq("eight adapted whole declaration",ed.after,eight.declaration);
  eq("eight donor identity",ed.owner,H.ident(I.PARENT));
  let ef=ed.before,er=ed.after;
  for(const d of ed.edits){eq("eight delta count "+d.before,ef.split(d.before).length-1,d.count);ef=ef.split(d.before).join(d.after);}
  for(const d of [...ed.edits].reverse())er=er.split(d.after).join(d.before);
  eq("eight exact forward",ef,ed.after);eq("eight exact reverse",er,ed.before);
  check("donor H value unused",parentStep.body.includes("_h14")&&!R.maskLeanPreservingLength(parentStep.body).replace("_h14","").includes("_h14"));
  eq("API eight delta",api.public_proof_adapters.eight,ed);
  const td=inv.transport_delta;
  eq("transport donor identity",td.owner,H.ident(I.P_RESIDUAL));
  for(const d of [...td.definitions,td.induction]){
    let f=d.before,r=d.after;
    for(const s of d.substitutions)f=f.split(s.before).join(s.after);
    for(const s of [...d.substitutions].reverse())r=r.split(s.after).join(s.before);
    eq("transport exact forward "+d.before.slice(0,55),f,d.after);
    eq("transport exact reverse "+d.after.slice(0,55),r,d.before);
    const bn=d.before.match(/^(?:def|theorem)\s+(\w+)/)[1],an=d.after.match(/^(?:def|theorem)\s+(\w+)/)[1];
    eq("transport original declaration "+bn,d.before,E.decl(I.P_RESIDUAL,bn));
    eq("transport new declaration "+an,d.after,E.decl(src,an));
  }
  eq("API transport delta",api.public_proof_adapters.transport,td);
  const pre=inv.preselection_explicit_construction;
  let preBefore=src;
  for(const d of [...pre.edits].reverse())preBefore=preBefore.split(d.after).join(d.before);
  eq("computed draft reconstructed identity",H.ident(preBefore),pre.before_identity);
  eq("computed draft not published",pre.before_status,"COMPUTED_DRAFT_NOT_PUBLISHED");
  let preAfter=preBefore;for(const d of pre.edits)preAfter=preAfter.split(d.before).join(d.after);
  eq("explicit construction exact forward",preAfter,src);
  eq("explicit construction selected identity",pre.after_identity,H.ident(src));
  const physical=E.apiDecl(src,"physical_cells"),next=E.apiDecl(src,"next_at");
  const scalar=E.apiDecl(src,"one_zero_one_zero_guarded"),zero=E.apiDecl(src,"one_growth_zero");
  const alias=E.apiDecl(src,"one_growth_one"),regular=E.apiDecl(src,"one_growth_regular"),packed=E.apiDecl(src,"packed_growing");
  check("one retains current first",/^by\s+refine ⟨state, \?_⟩/.test(one.body));
  check("eight retains current first",/^by\s+refine ⟨state, \?_⟩/.test(eight.body));
  check("generic step retains current first",/^by\s+refine ⟨state, \?_⟩/.test(step.body));
  check("whole initial state in one result",one.type.startsWith("H4NineAt W P q h p g u v i 1 9 9 1 0 1 0 ∧"));
  check("same original next call",one.body.includes("next_at W P q h p g u v i j ctx hu hv cu cv uv vq limit room state.1 exited before"));
  eq("one physical next invocation",(one.body.match(/next_at W P/g)||[]).length,1);
  check("room before next physical map",next.body.indexOf("have nextRoom : i + 1 < W")<next.body.indexOf("physical_cells W P q h p g u v (i + 1)"));
  check("G9 versus same low supplies room",next.body.includes("have g9 : g i = 9")&&next.body.includes("have exitSmall : g j ≤ 4"));
  check("full original guard",next.body.includes("nine_band_step P g i ag gend guard"));
  check("actual UV supplier",physical.body.includes("true_uv_at W u v q i hu hv cu cv uv vq room"));
  for(const s of["actual_growing_cell W q i aq qend positive room","actual_ng_cell P h i ah hend","actual_ng_cell P p i ap pend"])
    check("full physical map "+s,physical.body.includes(s));
  check("actual H/P inlet rewrites",one.body.includes("rw [hl, hb] at hc")&&one.body.includes("rw [pl, pb] at pc"));
  check("actual previous index normalization",one.body.includes("have previous : i + 1 - 1 = i")&&one.body.includes("simp only [previous] at qc"));
  check("four true profiles split",one.body.includes("rcases profiles with low | one | four | nine"));
  check("scalar true H inlet",scalar.binders.includes("(hc : Cell h p 1 0 hl hb)"));
  check("scalar true P inlet",scalar.binders.includes("(pc : Cell p g 1 0 pl pb)"));
  check("scalar complete guard domain",scalar.binders.includes("(domain : g = 9 ∨ g ≤ 4)"));
  check("H true reflected upper",scalar.body.includes("have hUpper : h ≤ 9"));
  check("P true reflected upper",scalar.body.includes("have pUpper : p ≤ 9"));
  check("H9 profile split",scalar.body.includes("by_cases h9 : h = 9"));
  check("P9 profile split",scalar.body.includes("by_cases p9 : p = 9"));
  check("small P guard split",scalar.body.includes("rcases domain with nine | low"));
  for(const s of["h = 0 ∧ p = 1 ∧ 3 ≤ g ∧ g ≤ 4","h = 1 ∧ p = 4 ∧ g = 9","h = 4 ∧ p = 9 ∧ g = 9","h = 9 ∧ p = 9 ∧ g = 9"])
    check("full scalar profile "+s,scalar.type.includes(s));
  check("packed Q9 explicit",packed.type.includes("x = 9 ∧ lo = l ∧ b = bi"));
  for(const d of[zero,alias,regular]){
    check("packed-one exact phase "+d.name,d.binders.includes("previous = 1 ∧ l = 0 ∧ outer = 0")&&d.binders.includes("previous = 10 ∧ l = 1 ∧ outer = 1"));
    check("packed-one boundary retained "+d.name,d.body.includes("rcases parts with small | boundary | high"));
    check("packed-one source "+d.name,d.body.includes("previous + l = 1 + 10 * outer")&&d.body.includes("packed_growing 1"));
  }
  eq("zero exact alias",zero.type,"previous = 10 ∧ l = 1 ∧ outer = 1 ∧\n      x = 9 ∧ lo = 1 ∧ b = 0 ∧ bi = 0");
  check("one normal zero alias",alias.type.includes("(x = 0 ∧ lo = 0 ∧ b = 0)"));
  check("one exceptional nine alias",alias.type.includes("x = 9 ∧ lo = 1 ∧ b = 1 ∧ bi = 1"));
  check("regular range excludes alias before quotient",regular.binders.includes("(lower : 4 ≤ h) (upper : h ≤ 9)"));
  check("low no false quotient assertion",!low.body.includes("/ 10"));
  check("oneFour no false quotient assertion",!oneFour.body.includes("/ 10"));
  for(const s of["q i = 9","carry q (i + 1) = 1","carry q (W - i) = 0","carry q (W - (i + 1)) = 0","q (i - 1) = 10","carry q i = 1","carry q (W - (i - 1)) = 1"])
    check("low true Q port "+s,low.body.includes(s));
  for(const s of["h i = 0 ∧ p i = 1 ∧ 3 ≤ g i ∧ g i ≤ 4","carry h (i + 1) = 0","carry h (P - (i + 1)) = 0","carry p (i + 1) = 0","g i = 3 + carry p (P - (i + 1))"])
    check("low complete H/P port "+s,low.body.includes(s));
  for(const d of[low,oneFour])check("full actual cells in "+d.name,d.body.includes("H4CellsAt W P q h p g u v i"));
  check("oneFour exact exceptional Q9",oneFour.body.includes("q i = 9 ∧ q (i - 1) = 10")&&oneFour.body.includes("carry q (W - (i + 1)) = 1"));
  check("oneFour H/P cuts",oneFour.body.includes("carry h (P - (i + 1)) = 1")&&oneFour.body.includes("carry p (P - (i + 1)) = 0"));
  check("full H4 departure",departure.body.includes("H4NineAt W P q h p g u v i 3 4 9 0 0 1 0"));
  check("both regular H9 phases",nine.body.includes("i 1 9 9 1 0 1 0")&&nine.body.includes("i 8 9 9 1 0 1 0"));
  check("same low branch endpoint",one.body.includes("obtain ⟨same, fullLow⟩ := lowAt gUpper"));
  check("H1 alias full normal and exceptional alternatives",one.body.includes("rcases aliases with zero | boundary")&&one.body.includes("old10, in1, outer1, q9, out1, back1, nextBack1"));
  check("H4 regular Q3/12",one.body.includes("q (i + 1) = 3 ∨ q (i + 1) = 12"));
  check("H9 regular Q8/17",one.body.includes("q (i + 1) = 8 ∨ q (i + 1) = 17"));
  eq("three G9 strict joins",(one.body.match(/nineAt g9/g)||[]).length,3);
  check("every step retains whole record",stepData.body.startsWith("BothReversedNineAt W P q h p g u v i ∧"));
  check("exact one-to-eight toggle",stepData.body.includes("u v i 1 9 9 1 0 1 0 ∧")&&stepData.body.includes("u v (i + 1) 8 9 9 1 0 1 0"));
  check("exact eight-to-one toggle",stepData.body.includes("u v i 8 9 9 1 0 1 0 ∧")&&stepData.body.includes("u v (i + 1) 1 9 9 1 0 1 0"));
  check("walk whole scoped forall",walk.body.includes("∀ t, t < count → BothReversedNineAt W P q h p g u v (i + t)"));
  check("exit original low first",exitData.body.startsWith("GrowingCoupledLowExit W P q h p g j ∧"));
  check("exit whole original before",exitData.body.includes("∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s"));
  for(const s of["∃ count, 0 < count ∧ i + count ≤ j","BothReversedWalk W P q h p g u v i count","BothReversedStepData W P q h p g u v (i + count - 1) j","i + count = j ∧ BothReversedLowAt","i + count < j ∧ BothReversedDepartureAt"])
    check("uniform complete field "+s,exitData.body.includes(s));
  check("same-j fuel induction",transport.body.includes("start + fuel = j")&&transport.body.includes("induction fuel with"));
  check("fuel0 same low contradiction",transport.body.includes("have low : g j ≤ 4 := exited.1.1.1"));
  check("recursive measure decreases",transport.body.includes("ih (start + 1) (by omega) nextState beforeNext"));
  check("original low before retained",transport.body.includes("refine ⟨state, exited, before, ?_⟩"));
  check("initial actual distance",transport.body.includes("seek (j - i) i (by omega) state before"));
  check("one endpoint no new selector",wrapper.body.includes("limit room (Or.inl state) exited before")&&wrapper.body.includes("exact ⟨state, retained.2⟩"));
  check("no actual wrapper or phase replacement",! /Canonical|orbit 196|previous_columns|TenCarryPhaseAt|FlatNineAt/.test(masked));
  check("H11 unchanged",! /h = 11|h \(i \+ 1\) = 11|H4NineAt[^\n]*5 11 4/.test(masked));
  eq("supply new predecessor calls",supply.exact_initial_context.new_actual_or_predecessor_calls,0);
  eq("supply full mode count",supply.exact_modes.length,5);
  eq("public own namespace",(I.PUBLIC.match(/^open Direct196Nongrowth.TwoEntryBothReversedNineTransport$/gm)||[]).length,1);
  eq("full own namespace",(I.FULL.match(/^open Direct196Nongrowth.TwoEntryBothReversedNineTransport$/gm)||[]).length,1);
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  for(const[k,c]of[["PUBLIC","public"],["PARENT_FULL","parent"],["FULL","full"]])eq("parsed complete inventory "+k,inventory(I[k]),api.counts[c]);
  eq("manual source topics",JSON.parse(I.TOPICS).count,40);
  for(const[k,v]of Object.entries(api.execution))eq("no execution "+k,v,0);
  check("no native readiness",api.scope.no_native_readiness===true);
  return {schema:"p196.392.both-reversed-nine.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
