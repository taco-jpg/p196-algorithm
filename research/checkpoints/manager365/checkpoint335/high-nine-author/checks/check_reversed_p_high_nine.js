function checkReversedPHighNine(H,E,R,X,F,I,M) {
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
  eq("one exact direct project import",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedPDepartureTransport"]);
  eq("source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no new admitted axiom or placeholder",!/(^|\n)\s*(axiom|sorry)\b|\badmit\b/.test(masked));
  check("no unavailable by_contra or Nat.find",! /\bby_contra\b|\bNat\.find(?:_spec|_min')?\b/.test(masked));
  check("no new actual predecessor supplier",! /previous_columns|canonical_step_digits|actual_two_fourteen/.test(masked));
  eq("public query count",api.public.length,1);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),22);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,0);
  eq("private declaration count",api.private.length,11);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,1);eq("parent full assertion count",old.length,346);eq("full assertion count",full.length,347);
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
  eq("new full public creation",inv.public_audit_creation.added_body,I.PUBLIC);
  eq("full additive forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
  eq("full exact inverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
  eq("unchanged direct parent source",inv.unchanged_parent.source,H.ident(I.PARENT));
  eq("unchanged direct parent full",inv.unchanged_parent.full,H.ident(I.PARENT_FULL));
  eq("unchanged parent API",inv.unchanged_parent.API,H.ident(I.PARENT_API));
  eq("unchanged parent public",inv.unchanged_parent.public,H.ident(I.PARENT_PUBLIC));
  eq("literal private donor count",api.copied_private.length,9);
  eq("source query inventory",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.source_query_inventory);
  const step=E.apiDecl(src,"reversed_p_high_nine_step"),prior=E.apiDecl(I.PARENT,"reversed_p_departure_step");
  const current="H4NineAt W P q h p g u v i 8 14 9 1 0 1 0";
  const arrived="H4NineAt W P q h p g u v (i + 1) 1 9 9 1 0 1 0";
  eq("literal22 other binders",step.binders,prior.binders.replace("ReversedPDepartureAt W P q h p g u v i",current));
  eq("public22 arity",step.arity,22);
  eq("exact whole endpoint",step.type,current+" ∧\n    i + 1 < j ∧ "+arrived);
  eq("exact binder supply old",supply.binder_transport.old,prior.binders);
  eq("exact binder supply new",supply.binder_transport.new,step.binders);
  eq("all complete public arguments",supply.public_arguments,api.public.map(d=>({name:d.name,binders:d.binders,args:d.args,arity:d.arity,type:d.type})));
  eq("no invented new predicate fields",supply.new_predicate_fields,[]);
  const parentAPI=JSON.parse(I.PARENT_API),parentDecision=JSON.parse(I.PARENT_DECISION),parentReceipt=JSON.parse(I.PARENT_RECEIPT);
  eq("parent API source",parentAPI.selected.source,H.ident(I.PARENT));
  eq("parent API full",parentAPI.selected.full,H.ident(I.PARENT_FULL));
  eq("parent API public",parentAPI.selected.public,H.ident(I.PARENT_PUBLIC));
  eq("parent receipt full",parentReceipt.selected.full,H.ident(I.PARENT_FULL));
  eq("parent receipt public",parentReceipt.selected.public,H.ident(I.PARENT_PUBLIC));
  eq("parent decision source",parentDecision.selected.source,H.ident(I.PARENT));
  eq("parent receipt source",parentReceipt.selected.source,H.ident(I.PARENT));
  eq("parent receipt decision",parentReceipt.decision,H.ident(I.PARENT_DECISION));
  eq("parent source status",parentAPI.status,"SOURCE_ONLY_UNCOMPILED");
  eq("parent review explicitly pending at construction",api.direct_imports[0].independent_review,"ROOT_PENDING_AT_CONSTRUCTION");
  const physical=E.apiDecl(src,"physical_cells"),next=E.apiDecl(src,"next_at");
  const packed=E.apiDecl(src,"packed_growing"),lower=E.apiDecl(src,"eight_growth_lower");
  const scalar=E.apiDecl(src,"one_zero_one_zero_forced_nine"),range=E.apiDecl(src,"eight_growth_range");
  check("proof preserves current first",/^by\s+refine ⟨state, \?_⟩/.test(step.body));
  check("same original next call",step.body.includes("next_at W P q h p g u v i j ctx hu hv cu cv uv vq limit room state.1 exited before"));
  eq("one original next call",(step.body.match(/next_at W P/g)||[]).length,1);
  check("true Q previous8/17 phase",step.body.includes("q i = 8 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0")&&step.body.includes("q i = 17 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1"));
  check("actual H inlet rewrite",step.body.includes("rw [hl, hb] at hc"));
  check("actual P inlet rewrite",step.body.includes("rw [pl, pb] at pc"));
  check("actual Q index normalization",step.body.includes("have previous : i + 1 - 1 = i")&&step.body.includes("simp only [previous] at qc"));
  check("genuine next UV",physical.body.includes("true_uv_at W u v q i hu hv cu cv uv vq room"));
  for(const s of["actual_growing_cell W q i aq qend positive room","actual_ng_cell P h i ah hend","actual_ng_cell P p i ap pend","rw [qh i (by omega)] at qc","rw [hp i (by omega)] at hc","rw [pg i (by omega)] at pc"])
    check("actual map supplier "+s,physical.body.includes(s));
  check("room derived before maps",next.body.indexOf("have nextRoom : i + 1 < W")<next.body.indexOf("physical_cells W P q h p g u v (i + 1)"));
  check("same g9 versus original low",next.body.includes("have g9 : g i = 9")&&next.body.includes("have exitSmall : g j ≤ 4"));
  check("whole guard consumed",next.body.includes("nine_band_step P g i ag gend guard"));
  check("before identifies exact low",next.body.includes("(before (i + 1) (by omega) (by omega)).1.1.1"));
  check("whole low retained",next.body.includes("by simpa only [same] using exited"));
  check("complete continued band",next.body.includes("nine_coupled_at P h p g")&&next.body.includes("growing_nine_at W P q h p g"));
  check("no further cell used",!step.body.includes("physical_cells")&&!step.body.includes("furtherRoom"));
  check("full packed Q9 branch",packed.type.includes("(x = 9 ∧ lo = l ∧ b = bi ∧ h + 10 * l = 9 + base + bi)"));
  check("lower full phase",lower.binders.includes("(previous = 8 ∧ l = 0 ∧ outer = 0)")&&lower.binders.includes("(previous = 17 ∧ l = 1 ∧ outer = 1)"));
  eq("lower exact proposition",lower.type,"7 ≤ h");
  check("lower retains boundary",lower.body.includes("rcases parts with small | boundary | high"));
  check("lower actual packed8",lower.body.includes("previous + l = 8 + 10 * outer")&&lower.body.includes("packed_growing 8"));
  check("scalar actual H1/0 inlet",scalar.binders.includes("(hc : Cell h p 1 0 hl hb)"));
  check("scalar actual P1/0 inlet",scalar.binders.includes("(pc : Cell p g 1 0 pl pb)"));
  check("scalar derived lower premise",scalar.binders.includes("(lower : 7 ≤ h)"));
  eq("scalar full forced state",scalar.type,"h = 9 ∧ p = 9 ∧ g = 9 ∧ hl = 1 ∧ hb = 0 ∧ pl = 1 ∧ pb = 0");
  check("scalar true H upper",scalar.body.includes("have hUpper : h ≤ 9"));
  check("scalar true P upper",scalar.body.includes("have pUpper : p ≤ 9"));
  check("scalar H nonnine contradiction",scalar.body.includes("by_cases nine : h = 9")&&scalar.body.includes("have hl0 : hl = 0"));
  for(const s of["have hl1 : hl = 1","have hb0 : hb = 0","have p9 : p = 9","have pl1 : pl = 1","have pb0 : pb = 0"])
    check("forced actual cut "+s,scalar.body.includes(s));
  check("range retains Q9 boundary",range.body.includes("rcases parts with small | boundary | high")&&range.body.includes("rcases phase with eight | seventeen <;> omega"));
  check("force H9 before Qrange",step.body.indexOf("one_zero_one_zero_forced_nine")<step.body.indexOf("eight_growth_range"));
  check("full actual coefficient bound",step.body.includes("ctx.2.1.2.2.1 (i + 1) nextRoom"));
  check("exact Qnext1/10",step.body.includes("q (i + 1) = 1 ∨ q (i + 1) = 10"));
  check("strict same exit from forced G9",step.body.includes("obtain ⟨nextStrict, nextBand⟩ := nineAt g9"));
  check("whole new cells retained",step.body.includes("have retained := cells")&&step.body.includes("nextStrict, nextBand, retained, h9, p9"));
  check("full true cuts returned",step.body.includes("qValues, qlValue, qbValue, hl1, hb0, pl1, pb0"));
  check("no specialized phase or new actual supplier",! /TenCarryPhaseAt|FlatNineAt|Canonical|orbit 196|Nat\.find|previous_columns/.test(masked));
  eq("new public definitions absent",api.public.filter(x=>x.kind==="def"),[]);
  check("no digit complement",! /complement/i.test(masked));
  check("H11 not classified",! /h = 11|h \(i \+ 1\) = 11|H4NineAt[^\n]*5 11 4/.test(masked));
  const owners=JSON.parse(I.OWNER_MATCH);
  for(const d of owners.owners){eq("bounded owner identity "+d.name,d.source_identity,H.ident(I[d.input]));eq("bounded owner full declaration "+d.name,d.declaration,E.decl(I[d.input],d.name));}
  eq("bounded P owner identity",owners.P_residual_source,H.ident(I.P_RESIDUAL));
  eq("bounded P full declaration",owners.P_residual,E.decl(I.P_RESIDUAL,"ReversedPNineAt"));
  eq("generic H4 owner identity",owners.generic_representation.source_identity,H.ident(I.H4_PARENT));
  eq("generic H4 full declaration",owners.generic_representation.declaration,E.decl(I.H4_PARENT,"H4NineAt"));
  const excerptInputs={ONE_STEP:I.OWNER_ONE_STEP,SOURCE:I.P_RESIDUAL,OLDER_PHASE:I.OLDER_PHASE,Q6:I.Q6,H_CHANGED:I.H_CHANGED,P_RESIDUAL:I.P_RESIDUAL};
  for(let i=0;i<owners.sources.length;i++){const d=owners.sources[i];check("bounded held excerpt "+i,typeof excerptInputs[d.input]==="string"&&excerptInputs[d.input].includes(d.excerpt));}
  eq("bounded nonmatching owners",owners.outlet_comparison.map(x=>x.match),[false,false,false,false]);
  check("bounded scope explicit",owners.scope.includes("no global absence claim"));
  eq("supply owner match",supply.owner_match,H.ident(I.OWNER_MATCH));
  eq("supply exact H outlets",supply.result.ordinary_reflected_H,[1,0]);
  eq("supply exact P outlets",supply.result.ordinary_reflected_P,[1,0]);
  eq("supply H11 untouched",supply.H11_unchanged,true);
  eq("public own namespace",(I.PUBLIC.match(/^open Direct196Nongrowth.TwoEntryReversedPHighNineReduction$/gm)||[]).length,1);
  eq("full own namespace",(I.FULL.match(/^open Direct196Nongrowth.TwoEntryReversedPHighNineReduction$/gm)||[]).length,1);
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  for(const[k,c]of[["PUBLIC","public"],["PARENT_FULL","parent"],["FULL","full"]])eq("parsed complete inventory "+k,inventory(I[k]),api.counts[c]);
  eq("manual source topics",JSON.parse(I.TOPICS).count,29);
  for(const[k,v]of Object.entries(api.execution))eq("no execution "+k,v,0);
  check("no native readiness",api.scope.no_native_readiness===true);
  return {schema:"p196.392.reversed-p-high-nine.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
