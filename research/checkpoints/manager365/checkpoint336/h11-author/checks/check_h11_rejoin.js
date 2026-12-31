function checkH11Rejoin(H,E,R,X,F,I,M) {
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
  eq("public query count",api.public.length,6);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),94);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,3);
  eq("private declaration count",api.private.length,17);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,6);eq("parent full assertion count",old.length,346);eq("full assertion count",full.length,352);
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
  eq("literal private copies",api.copied_private.length,9);
  eq("source query inventory",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.source_query_inventory);
  const first=E.apiDecl(src,"h11_first_step"),second=E.apiDecl(src,"h11_second_step"),macro=E.apiDecl(src,"h11_rejoin_to_existing_exit");
  const parentStep=E.apiDecl(I.PARENT,"reversed_p_departure_step");
  for(const[d,state]of[[first,"H4NineAt W P q h p g u v i 5 11 4 1 1 0 0"],[second,"H4NineAt W P q h p g u v i 6 11 4 1 1 0 1"],[macro,"H4NineAt W P q h p g u v i 5 11 4 1 1 0 0"]]){
    eq("literal22 context "+d.name,d.binders,parentStep.binders.replace("ReversedPDepartureAt W P q h p g u v i",state));
    eq("public22 arity "+d.name,d.arity,22);
  }
  eq("all full public argument supplies",supply.public_arguments,api.public.map(d=>({name:d.name,binders:d.binders,args:d.args,arity:d.arity,type:d.type})));
  eq("new whole predicate count",supply.new_predicate_fields.length,3);
  for(const d of api.public.filter(x=>x.kind==="def")){
    const row=supply.new_predicate_fields.find(x=>x.name===d.name);
    eq("whole scoped definition "+d.name,row.body,d.body);eq("whole scoped binders "+d.name,row.binders,d.binders);
    eq("one full bound field "+d.name,row.fields,[{scope:"ENTIRE_BOUND_DEFINITION",text:d.body}]);
  }
  const pa=JSON.parse(I.PARENT_API),pd=JSON.parse(I.PARENT_DECISION),pr=JSON.parse(I.PARENT_RECEIPT);
  for(const[k,input]of[["source","PARENT"],["public","PARENT_PUBLIC"],["full","PARENT_FULL"]]){
    eq("author parent API "+k,pa.selected[k],H.ident(I[input]));
    eq("author parent receipt "+k,pr.selected[k],H.ident(I[input]));
  }
  eq("author parent decision source",pd.selected.source,H.ident(I.PARENT));
  eq("author parent receipt decision",pr.decision,H.ident(I.PARENT_DECISION));
  const peer=JSON.parse(I.PARENT_PEER_DECISION),receipt=JSON.parse(I.PARENT_PEER_RECEIPT),pbind=api.direct_imports[0].independent_review;
  eq("parent peer exact decision",pbind.decision,H.ident(I.PARENT_PEER_DECISION));
  eq("parent peer exact receipt",pbind.receipt,H.ident(I.PARENT_PEER_RECEIPT));
  eq("parent peer complete binding",pbind.complete,receipt.complete);
  eq("parent peer receipt decision",receipt.decision,H.ident(I.PARENT_PEER_DECISION));
  eq("parent peer source-only status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  for(const[k,input]of[["source","PARENT"],["public","PARENT_PUBLIC"],["full","PARENT_FULL"],["API","PARENT_API"]]){
    eq("parent peer selected "+k,peer.selected[k],H.ident(I[input]));
    eq("parent peer receipt selected "+k,receipt.selected[k],H.ident(I[input]));
  }
  const adapt=inv.packed_five_adapter;let forward=adapt.before,reverse=adapt.after;
  for(const d of adapt.substitutions)forward=forward.split(d.before).join(d.after);
  for(const d of [...adapt.substitutions].reverse())reverse=reverse.split(d.after).join(d.before);
  eq("packed-five whole original",adapt.before,E.decl(I.PARENT,"six_growth_range"));
  eq("packed-five whole successor",adapt.after,E.decl(src,"five_growth_range"));
  eq("packed-five exact forward",forward,adapt.after);eq("packed-five exact inverse",reverse,adapt.before);
  eq("packed-five source owner",adapt.owner,H.ident(I.PARENT));
  eq("packed-five API record",api.packed_five_adapter,adapt);
  const low1=E.apiDecl(src,"H11FirstLowAt"),low2=E.apiDecl(src,"H11SecondLowAt"),data=E.apiDecl(src,"H11RejoinData");
  const physical=E.apiDecl(src,"physical_cells"),next=E.apiDecl(src,"next_at");
  const scalar1=E.apiDecl(src,"one_one_zero_zero_guarded"),scalar2=E.apiDecl(src,"one_one_zero_one_guarded");
  const five=E.apiDecl(src,"five_growth_range"),six15=E.apiDecl(src,"six_growth_fifteen"),six16=E.apiDecl(src,"six_growth_sixteen");
  const upper=E.apiDecl(src,"nine_zero_one_upper"),lower=E.apiDecl(src,"one_one_one_one_lower"),rejoin=E.apiDecl(src,"actual_reversed_h_rejoin");
  for(const d of[first,second])check("whole current first "+d.name,/^by\s+refine ⟨state, \?_⟩/.test(d.body));
  check("whole macro first",macro.body.includes("refine ⟨state, exited, before, ?_⟩"));
  check("complete start first in data",data.body.startsWith("H4NineAt W P q h p g u v i 5 11 4 1 1 0 0 ∧"));
  check("complete low in data",data.body.includes("GrowingCoupledLowExit W P q h p g j ∧"));
  check("complete before in data",data.body.includes("∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t"));
  check("first room before maps",next.body.indexOf("have nextRoom : i + 1 < W")<next.body.indexOf("physical_cells W P q h p g u v (i + 1)"));
  check("first room uses same low",next.body.includes("have exitSmall : g j ≤ 4 := exited.1.1.1"));
  check("same source guard",next.body.includes("nine_band_step P g i ag gend guard"));
  check("actual UV supplier",physical.body.includes("true_uv_at W u v q i hu hv cu cv uv vq room"));
  for(const d of[first,second]){
    check("same original j next call "+d.name,d.body.includes("next_at W P q h p g u v i j ctx hu hv cu cv uv vq limit room state.1 exited before"));
    check("true H inlet rewrite "+d.name,d.body.includes("rw [hl, hb] at hc"));
    check("true P inlet rewrite "+d.name,d.body.includes("rw [pl, pb] at pc"));
    check("previous Q index normalized "+d.name,d.body.includes("simp only [previous] at qc"));
    check("full cells kept "+d.name,d.body.includes("have retained := cells"));
  }
  check("first H1/1 input",scalar1.binders.includes("(hc : Cell h p 1 1 hl hb)"));
  check("first P0/0 input",scalar1.binders.includes("(pc : Cell p g 0 0 pl pb)"));
  check("second H1/1 input",scalar2.binders.includes("(hc : Cell h p 1 1 hl hb)"));
  check("second P0/1 input",scalar2.binders.includes("(pc : Cell p g 0 1 pl pb)"));
  for(const d of[scalar1,scalar2])check("same guard domain "+d.name,d.binders.includes("(domain : g = 9 ∨ g ≤ 4)"));
  for(const s of["h = 9 ∧ p = 0 ∧ g ≤ 1","h = 10 ∧ p = 1 ∧ 2 ≤ g ∧ g ≤ 3","h = 10 ∧ p = 2 ∧ g = 4","h = 11 ∧ p = 4 ∧ g = 9"])
    check("first true scalar profile "+s,scalar1.type.includes(s));
  for(const s of["h = 14 ∧ p = 10 ∧ g ≤ 1","h = 15 ∧ p = 11 ∧ 2 ≤ g ∧ g ≤ 3","h = 15 ∧ p = 12 ∧ g = 4","h = 14 ∧ p = 9 ∧ g = 9","h = 16 ∧ p = 14 ∧ g = 9"])
    check("second true scalar profile "+s,scalar2.type.includes(s));
  check("packed-five full current phases",five.binders.includes("previous = 5 ∧ l = 0 ∧ outer = 0")&&five.binders.includes("previous = 14 ∧ l = 1 ∧ outer = 1"));
  check("packed-five actual range",five.binders.includes("(lower : 9 ≤ h) (upper : h ≤ 11)"));
  check("packed-five Q9 checked",five.body.includes("rcases parts with small | boundary | high")&&five.body.includes("rcases phase with six | fifteen <;> omega"));
  check("first actual Q4/13",first.body.includes("q (i + 1) = 4 ∨ q (i + 1) = 13"));
  eq("first actual Q5/14 both low branches",(first.body.match(/q \(i \+ 1\) = 5 ∨ q \(i \+ 1\) = 14/g)||[]).length,2);
  check("first actual Q6/15 continuation",first.body.includes("q (i + 1) = 6 ∨ q (i + 1) = 15"));
  check("middle exact ports retained",data.body.includes("H4NineAt W P q h p g u v (i + 1) 6 11 4 1 1 0 1"));
  for(const d of[low1,low2])check("full physical low "+d.name,d.body.includes("GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i"));
  for(const s of["h i = 9 ∧ p i = 0","h i = 10 ∧ p i = 1","h i = 10 ∧ p i = 2","q i = 4 ∨ q i = 13","q i = 5 ∨ q i = 14"])
    check("first full low mode "+s,low1.body.includes(s));
  for(const s of["h i = 14 ∧ p i = 10","h i = 15","p i = 11","p i = 12","q i = 8 ∨ q i = 17"])
    check("second full low mode "+s,low2.body.includes(s));
  check("H15 regular Q18",low2.body.includes("q i = 18 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1"));
  for(const s of["q i = 9 ∧ q (i - 1) = 6","carry q i = 0","carry q (W - (i - 1)) = 0","carry q (i + 1) = 0","carry q (W - i) = 0","carry q (W - (i + 1)) = 0"])
    check("H15 true alias port "+s,low2.body.includes(s));
  check("H15 alias not quotient-collapsed",six15.type.includes("x = 18 ∧ lo = 1 ∧ b = 1")&&six15.type.includes("x = 9 ∧ lo = 0 ∧ b = 0 ∧ bi = 0"));
  check("H16 exact nonlow alias",six16.type.includes("previous = 6 ∧ l = 0 ∧ outer = 0")&&six16.type.includes("x = 9 ∧ lo = 0 ∧ b = 1 ∧ bi = 1"));
  for(const d of[six15,six16])check("six Q9 full split "+d.name,d.body.includes("rcases parts with small | boundary | high"));
  check("five second profiles preserved",second.body.includes("rcases profiles with low0 | low1 | low2 | regular | boundaryNine"));
  const aliasStart=second.body.indexOf("rcases boundaryNine with");
  const aliasBody=second.body.slice(aliasStart);
  check("alias derived before further room",aliasBody.indexOf("six_growth_sixteen")<aliasBody.indexOf("have furtherRoom"));
  check("same G9 strict before further room",aliasBody.indexOf("nineAt g9")<aliasBody.indexOf("have furtherRoom"));
  check("further room before physical map",aliasBody.indexOf("have furtherRoom : i + 1 + 1 < W")<aliasBody.indexOf("physical_cells W P q h p g u v (i + 1 + 1)"));
  check("same actual following context",aliasBody.includes("ctx hu hv cu cv uv vq (by omega) furtherRoom"));
  check("actual following Q normalization",aliasBody.includes("simp only [previous2] at qc2")&&aliasBody.includes("rw [q9, out0, back1] at qc2"));
  check("actual following H/P cuts",aliasBody.includes("rw [hl1, hb1] at hc2")&&aliasBody.includes("rw [pl1, pb1] at pc2"));
  check("Q upper exact inputs",upper.binders.includes("(qc : GCell x 9 h 0 1 lo b bi)"));
  eq("Q upper exact bound",upper.type,"h ≤ 9");
  check("following Q9 explicit",upper.body.includes("by_cases nine : x = 9")&&upper.body.includes("have boundary : h = 8 + bi"));
  check("H/P lower actual inlets",lower.binders.includes("(hc : Cell h p 1 1 hl hb) (pc : Cell p g 1 1 pl pb)"));
  eq("H/P lower exact bound",lower.type,"14 ≤ h");
  check("H/P lower uses reflected P",lower.body.includes("have pLower : 9 ≤ p"));
  check("both following bounds use same H index",aliasBody.includes("nine_zero_one_upper (q (i + 1 + 1)) (h (i + 1 + 1))")&&aliasBody.includes("one_one_one_one_lower (h (i + 1 + 1))"));
  check("regular exact H4 rejoin",second.type.includes("H4NineAt W P q h p g u v (i + 1) 8 14 9 1 0 0 1"));
  check("full rejoin input",rejoin.binders.includes("H4NineAt W P q h p g u v i 8 14 9 1 0 0 1"));
  eq("exact rejoin result",rejoin.type,"ReversedHNineAt W P q h p g u v i");
  check("full UV extracted from same cells",rejoin.body.includes("cells.2.2.1"));
  check("allowed H14 disjunction",rejoin.body.includes("Or.inr h14"));
  check("Q8/17 owner branch",rejoin.body.includes("Or.inr ?_")&&rejoin.body.includes("rcases qModes with eight | seventeen"));
  eq("rejoin owner source",supply.exact_rejoin.owner_source,H.ident(I.H_CHANGED));
  eq("whole rejoin owner body",supply.exact_rejoin.owner_complete_definition,E.decl(I.H_CHANGED,"ReversedHNineAt"));
  eq("whole rejoin adapter",supply.exact_rejoin.adapter,rejoin.declaration);
  eq("one existing transport call",(macro.body.match(/\breversed_h_to_existing_exit W P/g)||[]).length,1);
  check("same original j transport",macro.body.includes("reversed_h_to_existing_exit W P q h p g u v (i + 2) j"));
  check("matched state before owner call",macro.body.indexOf("have endMatched : ReversedHNineAt")<macro.body.indexOf("reversed_h_to_existing_exit W P"));
  check("same original low supplied",macro.body.includes("room endMatched exited endBefore"));
  check("before restricted internally",macro.body.includes("exact before t (by omega) hi"));
  check("full owner result retained",macro.body.includes("endStrict, endState, transported.1, transported.2"));
  check("first low exact j",data.body.includes("j = i + 1 ∧ H11FirstLowAt"));
  check("second low exact j",data.body.includes("j = i + 2 ∧ H11SecondLowAt"));
  check("entire existing endpoint",data.body.includes("ReversedHExitData W P q h p g u v (i + 2) j"));
  check("no fresh actual/predecessor or flat recast",! /Canonical|orbit 196|previous_columns|TenCarryPhaseAt|FlatNineAt|Nat\.find/.test(masked));
  eq("no new selector supply",supply.original_context.new_exit_or_predecessor_calls,0);
  eq("public own namespace",(I.PUBLIC.match(/^open Direct196Nongrowth.TwoEntryH11RejoinTransport$/gm)||[]).length,1);
  eq("full own namespace",(I.FULL.match(/^open Direct196Nongrowth.TwoEntryH11RejoinTransport$/gm)||[]).length,1);
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  for(const[k,c]of[["PUBLIC","public"],["PARENT_FULL","parent"],["FULL","full"]])eq("parsed complete inventory "+k,inventory(I[k]),api.counts[c]);
  eq("manual source topics",JSON.parse(I.TOPICS).count,40);
  for(const[k,v]of Object.entries(api.execution))eq("no execution "+k,v,0);
  check("no native readiness",api.scope.no_native_readiness===true);
  return {schema:"p196.392.h11-rejoin.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
