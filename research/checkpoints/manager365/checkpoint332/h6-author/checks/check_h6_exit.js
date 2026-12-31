function checkReversedHSixExit(H,E,R,X,F,I,M) {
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
  eq("one exact direct project import",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedHNineTransport"]);
  eq("source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no new admitted axiom or placeholder",!/(^|\n)\s*(axiom|sorry)\b|\badmit\b/.test(masked));
  check("no unavailable by_contra or Nat.find",! /\bby_contra\b|\bNat\.find(?:_spec|_min')?\b/.test(masked));
  check("no new actual predecessor supplier",! /previous_columns|canonical_step_digits|actual_two_fourteen/.test(masked));
  eq("public query count",api.public.length,6);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),97);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,3);
  eq("private declaration count",api.private.length,8);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,6);eq("parent full assertion count",old.length,324);eq("full assertion count",full.length,330);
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
  eq("full audit forward inverse",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
  eq("full audit backward inverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
  eq("new source creation",inv.source_creation.added_body,src);
  eq("new public audit creation",inv.public_audit_creation.added_body,I.PUBLIC);
  eq("inverse source identity",inv.source_creation.after_identity,H.ident(src));
  eq("inverse full identity",inv.full_audit.after_identity,H.ident(I.FULL));

  const generic=E.apiDecl(src,"reversed_h_to_existing_exit_resolve_six"),oldGeneric=E.apiDecl(I.PARENT,"reversed_h_to_existing_exit");
  eq("original22 binders",generic.binders,oldGeneric.binders);
  eq("original22 arity",generic.arity,22);
  eq("whole generic parent first",F.rightSpineFields(generic.type,R.maskLeanPreservingLength)[0].text,"("+oldGeneric.type+")");
  eq("generic supply old",supply.parent_generic,oldGeneric.type);eq("generic supply new",supply.new_generic,generic.type);
  eq("ordered public supply",supply.public_arguments,api.public.map(d=>({name:d.name,args:d.args,arity:d.arity})));
  for(const d of api.public.filter(d=>d.kind==="def")){
    const r=supply.new_predicate_fields.find(x=>x.name===d.name);
    eq("whole body "+d.name,r.body,d.body);eq("whole body binders "+d.name,r.binders,d.binders);
    eq("one scope field "+d.name,r.fields.length,1);eq("no free fragments "+d.name,r.fields[0].text,d.body);
  }
  eq("original departure owner",supply.original_departure,E.apiDecl(I.PARENT,"ReversedHDepartureAt"));
  eq("original exit owner",supply.original_exit,E.apiDecl(I.PARENT,"ReversedHExitData"));
  const at=E.apiDecl(src,"H6FollowingAt"),ports=E.apiDecl(src,"H6FollowingPorts"),actual=E.apiDecl(src,"h_six_departure_to_same_exit");
  const upper=E.apiDecl(src,"five_fourteen_growing_upper").body,hp=E.apiDecl(src,"zero_one_one_one_low").body,scalar=E.apiDecl(src,"h6_following_ports").body;
  check("true upper packed equation",upper.includes("previous + l = 5 + 10 * outer")&&upper.includes("h + 10 * qo = x + 5 + qb"));
  check("true upper quotient use",upper.includes("have qo1 : qo = 1 := by omega"));
  check("H and P reflected lower bounds",hp.includes("have hLower : 9 ≤ h")&&hp.includes("have pLower : 9 ≤ p"));
  check("H9 branch explicit",hp.includes("by_cases h9 : h = 9"));
  check("H14 branch explicit",hp.includes("by_cases same : h = 14"));
  check("H15 equation",hp.includes("p = 10 + hb")&&E.apiDecl(src,"zero_one_one_one_low").type.includes("g = 1 + 2 * hb + pb"));
  check("no scalar output-domain premise",! /domain|g = 9 ∨/.test(E.apiDecl(src,"zero_one_one_one_low").header));
  check("scalar retains original premises first",scalar.includes("refine ⟨phase, qc, hc, pc, ?_⟩"));
  check("Q previous-five correlation",scalar.includes("have priorFive : l = 0 → previous = 5 ∧ outer = 0"));
  check("three symbolic Q regions",scalar.includes("x ≤ 8 ∨ x = 9 ∨ 10 ≤ x"));
  check("Q9 low-back true nextbit",scalar.includes("have qi0 : qi = 0 := by omega"));
  check("Q9 high-back true nextbit",scalar.includes("have qi1 : qi = 1 := by omega"));
  const subst=(body,map)=>body.replace(/\b[a-zA-Z_][a-zA-Z_0-9]*\b/g,t=>Object.prototype.hasOwnProperty.call(map,t)?"("+map[t]+")":t);
  const qBody=subst(E.apiDecl(src,"GCell").body,{x:"x",previous:"previous",y:"h",l:"l",outer:"outer",lo:"qo",b:"qb",bi:"qi"});
  const hBody=subst(E.apiDecl(src,"Cell").body,{x:"h",y:"p",l:"0",h:"1",lo:"hl",bi:"hb"});
  const pBody=subst(E.apiDecl(src,"Cell").body,{x:"p",y:"g",l:"1",h:"1",lo:"pl",bi:"pb"});
  for(const[n,b]of[["Q",qBody],["H",hBody],["P",pBody]])check("public complete "+n+" cell",ports.body.includes("("+b+")"));
  check("public body no private Cell symbol",! /\bCell\b|\bGCell\b/.test(ports.body));
  check("Q4/13 retained",ports.body.includes("x = 4 ∧ qo = 0 ∧ qb = 0")&&ports.body.includes("x = 13 ∧ qo = 1 ∧ qb = 1"));
  check("Q9/18 retained",ports.body.includes("x = 9 ∧ previous = 5 ∧ l = 0 ∧ outer = 0 ∧ qo = 0 ∧ qb = 0 ∧ qi = 0")&&ports.body.includes("x = 18 ∧ qo = 1 ∧ qb = 1"));
  check("Q9 high-back retained",ports.body.includes("qo = 0 ∧ qb = 1 ∧ qi = 1"));
  check("actual next U V kept",at.body.includes("TrueUVAt W u v q (s + 1)"));
  check("actual H P inlet equalities kept",at.body.includes("carry h (s + 1) = 0 ∧ carry h (P - (s + 1)) = 1")&&at.body.includes("carry p (s + 1) = 1 ∧ carry p (P - (s + 1)) = 1"));
  check("actual Q reflection slots",at.body.includes("(carry q (W - s))")&&at.body.includes("(carry q (W - (s + 1)))")&&at.body.includes("(carry q (W - (s + 2)))"));
  eq("original departure first",F.rightSpineFields(actual.type,R.maskLeanPreservingLength)[0].text,"ReversedHDepartureAt W P q h p g u v s");
  check("current nine and original exit",actual.body.includes("departure.1.1.1.1")&&actual.body.includes("exited.1.1.1"));
  check("room precedes all next maps",actual.body.indexOf("have nextRoom : s + 1 < W")<actual.body.indexOf("actual_growing_cell W q (s + 1)"));
  check("true H6 case from original",actual.body.includes("rcases modes with four | sixPorts")&&actual.body.includes("qModes, hl, hb, pl, pb"));
  check("actual phase from true current cuts",actual.body.includes("q s = 5 ∧ carry q (s + 1) = 0")&&actual.body.includes("q s = 14 ∧ carry q (s + 1) = 1"));
  check("shift normalized",actual.body.includes("have previous : s + 1 - 1 = s")&&actual.body.includes("have index : s + 1 + 1 = s + 2"));
  check("Q shift simp exact",actual.body.includes("simp only [previous, index] at qc"));
  check("H P index simp exact",actual.body.includes("simp only [index] at hc")&&actual.body.includes("simp only [index] at pc"));
  check("H P genuine inlet substitutions",actual.body.includes("rw [hp (s + 1) (by omega), hl, hb] at hc")&&actual.body.includes("rw [pg (s + 1) (by omega), pl, pb] at pc"));
  check("actual low from complete ports",actual.body.includes("have small : g (s + 1) ≤ 4 := ports.2.2.2.2.1"));
  check("same j from original before",actual.body.includes("have same : j = s + 1")&&actual.body.includes("(before (s + 1) (by omega) (by omega)).1.1.1"));
  check("whole old exit transferred",actual.body.includes("by simpa only [same] using exited"));
  check("no wrong ReversedHLowAt cast",! /ReversedHLowAt/.test(actual.body)&&! /ReversedHLowAt/.test(at.body));
  const resolve=E.apiDecl(src,"reversed_h_exit_resolve_six"),resolved=E.apiDecl(src,"ReversedHSixResolvedData");
  eq("whole old ExitData first",F.rightSpineFields(resolve.type,R.maskLeanPreservingLength)[0].text,"ReversedHExitData W P q h p g u v i j");
  check("old count destructured once",resolve.body.includes("rcases old with ⟨exited, before, count, positive, bounded, walk, lastStep, outcome⟩"));
  check("old count walk lastStep retained",resolve.body.includes("refine ⟨count, positive, bounded, walk, lastStep, ?_⟩"));
  check("old low unchanged",resolve.body.includes("rcases outcome with low | departureCase\n  · exact Or.inl low"));
  check("H4 unchanged",resolve.body.includes("exact Or.inr (Or.inl ⟨strict, kept, four.1⟩)"));
  check("H6 same old endpoint",resolve.body.includes("(i + count) j ctx hu hv cu cv uv vq bounded room kept six.1 exited beforeTail"));
  check("H6 same j relation",resolve.body.includes("completed.2.1.symm")&&resolve.body.includes("completed.2.2"));
  check("resolved data all boundary cases",resolved.body.includes("i + count = j ∧ ReversedHLowAt")&&resolved.body.includes("h (i + count) = 4")&&resolved.body.includes("i + count + 1 = j"));
  eq("one uniform parent call",(generic.body.match(/reversed_h_to_existing_exit W P/g)||[]).length,1);
  eq("one resolver call",(generic.body.match(/reversed_h_exit_resolve_six W P/g)||[]).length,1);
  check("no new minimum or return selection",! /Nat\.find|least_existing_nat|growing_first_low_exit_by_center|growing_finite_run_or_exit/.test(masked));
  eq("public own namespace",(I.PUBLIC.match(/^open Direct196Nongrowth.TwoEntryReversedHSixExit$/gm)||[]).length,1);
  eq("full own namespace",(I.FULL.match(/^open Direct196Nongrowth.TwoEntryReversedHSixExit$/gm)||[]).length,1);
  eq("source exact query list",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.public.map(d=>d.name));
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  for(const[k,c]of[["PUBLIC","public"],["PARENT_FULL","parent"],["FULL","full"]])eq("parsed full inventory "+k,inventory(I[k]),api.counts[c]);
  eq("manual topic count",JSON.parse(I.TOPICS).count,32);
  for(const[k,v]of Object.entries(api.execution))eq("no execution "+k,v,0);
  check("no native readiness",api.scope.native_readiness===false);
  return {schema:"p196.392.reversed-h-six-exit.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
