function checkReversedPHigh(H,E,R,X,F,I,M) {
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
  eq("one exact direct project import",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedPNineTransport"]);
  eq("source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no new admitted axiom or placeholder",!/(^|\n)\s*(axiom|sorry)\b|\badmit\b/.test(masked));
  check("no unavailable by_contra or Nat.find",! /\bby_contra\b|\bNat\.find(?:_spec|_min')?\b/.test(masked));
  check("no new actual predecessor supplier",! /previous_columns|canonical_step_digits|actual_two_fourteen/.test(masked));
  eq("public query count",api.public.length,3);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),41);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,2);
  eq("private declaration count",api.private.length,10);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,3);eq("parent full assertion count",old.length,343);eq("full assertion count",full.length,346);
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
  eq("literal private donor count",api.copied_private.length,8);
  eq("source query inventory",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.source_query_inventory);
  const step=E.apiDecl(src,"reversed_p_departure_step"),low=E.apiDecl(src,"ReversedPHighLowAt"),data=E.apiDecl(src,"ReversedPHighStepData");
  const prior=E.apiDecl(I.PARENT,"reversed_p_eight_step"),state=E.apiDecl(I.PARENT,"ReversedPDepartureAt");
  eq("literal22 other binders",step.binders,prior.binders.replace("H4NineAt W P q h p g u v i 8 9 9 0 1 1 0","ReversedPDepartureAt W P q h p g u v i"));
  eq("public22 arity",step.arity,22);
  eq("parent departure full body",supply.parent_departure.body,state.body);
  eq("parent departure actual owner",supply.parent_departure.owner,H.ident(I.PARENT));
  eq("whole H4 state supplier",supply.true_state.body,E.apiDecl(I.H4_PARENT,"H4NineAt").body);
  eq("whole physical cells supplier",supply.true_state.cells,E.apiDecl(I.H4_PARENT,"H4CellsAt").body);
  eq("H4 state owner",supply.true_state.owner,H.ident(I.H4_PARENT));
  eq("exact binder supply old",supply.binder_transport.old,prior.binders);
  eq("exact binder supply new",supply.binder_transport.new,step.binders);
  eq("all complete public arguments",supply.public_arguments,api.public.map(d=>({name:d.name,binders:d.binders,args:d.args,arity:d.arity,type:d.type})));
  for(const d of api.public.filter(d=>d.kind==="def")){
    const r=supply.new_predicate_fields.find(x=>x.name===d.name);
    eq("whole bound body "+d.name,r.body,d.body);eq("whole bound binder "+d.name,r.binders,d.binders);
    eq("one whole scoped field "+d.name,r.fields,[{scope:"ENTIRE_BOUND_DEFINITION",text:d.body}]);
  }
  const parentAPI=JSON.parse(I.PARENT_API),parentDecision=JSON.parse(I.PARENT_DECISION),parentReceipt=JSON.parse(I.PARENT_RECEIPT);
  eq("parent API source",parentAPI.selected.source,H.ident(I.PARENT));
  eq("parent API full",parentAPI.selected.full,H.ident(I.PARENT_FULL));
  eq("parent API public",parentAPI.selected.public,H.ident(I.PARENT_PUBLIC));
  eq("parent receipt full",parentReceipt.selected.full,H.ident(I.PARENT_FULL));
  eq("parent receipt public",parentReceipt.selected.public,H.ident(I.PARENT_PUBLIC));
  eq("unchanged public inverse",inv.unchanged_parent.public,H.ident(I.PARENT_PUBLIC));
  eq("parent decision source",parentDecision.selected.source,H.ident(I.PARENT));
  eq("parent receipt source",parentReceipt.selected.source,H.ident(I.PARENT));
  eq("parent receipt decision",parentReceipt.decision,H.ident(I.PARENT_DECISION));
  eq("parent source status",parentAPI.status,"SOURCE_ONLY_UNCOMPILED");
  eq("parent review explicitly pending",api.direct_imports[0].independent_review,"ROOT_PENDING_AT_CONSTRUCTION");
  const physical=E.apiDecl(src,"physical_cells"),next=E.apiDecl(src,"next_at"),scalar=E.apiDecl(src,"one_one_one_zero_guarded"),range=E.apiDecl(src,"six_growth_range");
  check("full current departure first",data.body.startsWith("ReversedPDepartureAt W P q h p g u v i ∧"));
  check("proof preserves current first",/^by\s+refine ⟨state, \?_⟩/.test(step.body));
  check("same original next call",step.body.includes("next_at W P q h p g u v i j ctx hu hv cu cv uv vq limit room state.1 exited before"));
  eq("one original next call",(step.body.match(/next_at W P/g)||[]).length,1);
  check("true Q prior6/15 phase",step.body.includes("q i = 6 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0")&&step.body.includes("q i = 15 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1"));
  check("actual H inlet rewrites",step.body.includes("rw [hl, hb] at hc"));
  check("actual P inlet rewrites",step.body.includes("rw [pl, pb] at pc"));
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
  check("scalar actual inlet H1/1",scalar.binders.includes("(hc : Cell h p 1 1 hl hb)"));
  check("scalar actual inlet P1/0",scalar.binders.includes("(pc : Cell p g 1 0 pl pb)"));
  check("scalar guarded domain only",scalar.binders.includes("(domain : g = 9 ∨ g ≤ 4)"));
  check("scalar H reflected lower",scalar.body.includes("have hLower : 9 ≤ h"));
  check("scalar actual H ordinary1",scalar.body.includes("have hl1 : hl = 1"));
  check("scalar P reflected upper",scalar.body.includes("have pUpper : p ≤ 9"));
  check("scalar true P9 split",scalar.body.includes("by_cases p9 : p = 9"));
  check("scalar small low split",scalar.body.includes("have pSmall : p ≤ 1")&&scalar.body.includes("by_cases p0 : p = 0"));
  for(const s of["h = 9 ∧ p = 0 ∧ 1 ≤ g ∧ g ≤ 2","h = 10 ∧ p = 1 ∧ 3 ≤ g ∧ g ≤ 4","h = 11 ∧ p = 4 ∧ hl = 1 ∧ hb = 1 ∧ pl = 0 ∧ pb = 0","h = 14 ∧ p = 9 ∧ hl = 1 ∧ hb = 0 ∧ pl = 1 ∧ pb = 0"])
    check("exact scalar successor "+s,scalar.type.includes(s));
  check("packed actual prior6/15",range.body.includes("previous + l = 6 + 10 * outer"));
  check("Q9 separate three-region proof",range.body.includes("rcases parts with small | boundary | high"));
  check("Q9 both real previous branches",range.body.includes("rcases phase with six | fifteen <;> omega"));
  check("exact packed-six output",range.type==="lo = x / 10 ∧ b = x / 10 ∧ x + 6 = h + 9 * (x / 10)");
  eq("four actual Q applications",(step.body.match(/:= six_growth_range/g)||[]).length,4);
  check("all four scalar modes processed",step.body.includes("rcases hpCases with lowNine | lowTen | high")&&step.body.includes("rcases high with ⟨g9, eleven | fourteen⟩"));
  for(const s of["q (i + 1) = 3 ∨ q (i + 1) = 12","q (i + 1) = 4 ∨ q (i + 1) = 13","q (i + 1) = 5 ∨ q (i + 1) = 14","q (i + 1) = 8 ∨ q (i + 1) = 17"])
    check("actual Q successor "+s,step.body.includes(s));
  eq("two same low supplier uses",(step.body.match(/:= lowAt/g)||[]).length,2);
  eq("two continued same before uses",(step.body.match(/:= nineAt g9/g)||[]).length,2);
  check("full low record first",low.body.startsWith("GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧"));
  for(const s of["carry h i = 1","carry h (P - i) = 1","carry p i = 1","carry p (P - i) = 0","carry h (i + 1) = 1","carry p (i + 1) = 0","g i = 2 * p i + 1 + carry p (P - (i + 1))","carry q (i + 1) = q i / 10","carry q (W - i) = q i / 10","q (i - 1) = 6","q (i - 1) = 15"])
    check("full low true port "+s,low.body.includes(s));
  check("first low complete exact mode",low.body.includes("h i = 9 ∧ p i = 0 ∧ 1 ≤ g i ∧ g i ≤ 2")&&low.body.includes("carry h (P - (i + 1)) = 1 ∧ (q i = 3 ∨ q i = 12)"));
  check("second low complete exact mode",low.body.includes("h i = 10 ∧ p i = 1 ∧ 3 ≤ g i ∧ g i ≤ 4")&&low.body.includes("carry h (P - (i + 1)) = 0 ∧ (q i = 4 ∨ q i = 13)"));
  check("same low endpoint",data.body.includes("j = i + 1 ∧ ReversedPHighLowAt"));
  check("H11 remains explicit",data.body.includes("i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 5 11 4 1 1 0 0"));
  check("H14 remains explicit",data.body.includes("i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 8 14 9 1 0 1 0"));
  check("no H12 contradiction reused",!masked.includes("one_zero_zero_zero_small")&&!masked.includes("four_growth_lower"));
  check("no specialized phase or new actual supplier",! /TenCarryPhaseAt|FlatNineAt|Canonical|orbit 196|Nat\.find|previous_columns/.test(masked));
  eq("supply exact successor count",supply.exact_successors.length,4);
  eq("supply no new selector",supply.original_context.new_exit_or_predecessor_calls,0);
  eq("public own namespace",(I.PUBLIC.match(/^open Direct196Nongrowth.TwoEntryReversedPDepartureTransport$/gm)||[]).length,1);
  eq("full own namespace",(I.FULL.match(/^open Direct196Nongrowth.TwoEntryReversedPDepartureTransport$/gm)||[]).length,1);
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  for(const[k,c]of[["PUBLIC","public"],["PARENT_FULL","parent"],["FULL","full"]])eq("parsed complete inventory "+k,inventory(I[k]),api.counts[c]);
  eq("manual source topics",JSON.parse(I.TOPICS).count,32);
  for(const[k,v]of Object.entries(api.execution))eq("no execution "+k,v,0);
  check("no native readiness",api.scope.no_native_readiness===true);
  return {schema:"p196.392.reversed-p-high.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
