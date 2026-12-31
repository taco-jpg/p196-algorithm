function checkFifteenReversedHComposition(H,E,R,X,F,I,M) {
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
  eq("one exact direct project import",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedHNineTransport","import P196.Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture"]);
  eq("source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no new admitted axiom or placeholder",!/(^|\n)\s*(axiom|sorry)\b|\badmit\b/.test(masked));
  check("no unavailable by_contra or Nat.find",! /\bby_contra\b|\bNat\.find(?:_spec|_min')?\b/.test(masked));
  check("no new actual predecessor supplier",! /previous_columns|canonical_step_digits|actual_two_fourteen/.test(masked));
  eq("public query count",api.public.length,6);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),97);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,2);
  eq("private declaration count",api.private.length,0);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,6);eq("parent full assertion count",old.length,324);eq("full assertion count",full.length,336);
  eq("public exact query inventory",pq,api.public.map(d=>d.qualified));eq("whole full query inventory",fq,api.full_query_inventory);
  for(let i=0;i<old.length;i++){eq("inherited literal assertion "+i,full[i],old[i]);eq("inherited exact axiom request "+i,fq[i],oq[i]);}
  for(let i=0;i<api.public.length;i++){
    const d=api.public[i],a=E.apiDecl(src,d.name);
    for(const k of["header","binders","type","args","arity","body","declaration","qualified"])eq("public "+d.name+" "+k,a[k],d[k]);
    eq("public exact full application "+d.name,pub[i],E.publicExample(a));
    eq("full appended application "+d.name,full[old.length+6+i],pub[i]);
    eq("full appended axiom request "+d.name,fq[old.length+6+i],d.qualified);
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

  const q15=X(I.Q15_PUBLIC),q15queries=[...I.Q15_PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("Q15 original query count",q15.length,6);
  for(let i=0;i<6;i++){eq("Q15 literal full assertion "+i,full[old.length+i],q15[i]);eq("Q15 literal query "+i,fq[old.length+i],q15queries[i]);}
  const generic=E.apiDecl(src,"ten_phase_fifteen_reversed_h"),oldGeneric=E.apiDecl(I.Q15,"ten_phase_fifteen_departure");
  const endpoint=E.apiDecl(src,"seventeen_fifteen_reversed_h_departures"),oldEndpoint=E.apiDecl(I.PARENT,"seventeen_fifteen_reversed_h_transport");
  eq("generic24 binders literal",generic.binders,oldGeneric.binders);
  eq("raw17 binders literal",endpoint.binders,oldEndpoint.binders);
  eq("generic whole result first",F.rightSpineFields(generic.type,R.maskLeanPreservingLength)[0].text,"("+oldGeneric.type+")");
  eq("raw whole result first",F.rightSpineFields(endpoint.type,R.maskLeanPreservingLength)[0].text,"("+oldEndpoint.type+")");
  eq("generic arity24",generic.arity,24);eq("endpoint arity17",endpoint.arity,17);
  eq("supply generic old",supply.parent_generic,oldGeneric.type);eq("supply generic new",supply.new_generic,generic.type);
  eq("supply raw old",supply.parent_endpoint,oldEndpoint.type);eq("supply raw new",supply.new_endpoint,endpoint.type);
  eq("public ordered supply",supply.public_arguments,api.public.map(d=>({name:d.name,args:d.args,arity:d.arity})));
  for(const d of api.public.filter(d=>d.kind==="def")){
    const record=supply.new_predicate_fields.find(x=>x.name===d.name);
    eq("whole quantified body "+d.name,record.body,d.body);eq("one scoped field "+d.name,record.fields.length,1);
    eq("full field text "+d.name,record.fields[0].text,d.body);
    eq("explicit quantifier scope "+d.name,record.scope_mode,"WHOLE_QUANTIFIED_BODY_NOT_FREE_CONSEQUENT_FRAGMENTS");
  }
  eq("whole original Q15 data declaration",supply.original_Q15_data.declaration,E.apiDecl(I.Q15,"FifteenDepartureData"));
  eq("original23 fields",supply.original_Q15_data.fields,F.rightSpineFields(E.apiDecl(I.Q15,"FifteenDepartureData").body,R.maskLeanPreservingLength));
  eq("original data field count",supply.original_Q15_data.fields.length,23);
  eq("whole following declaration",supply.original_following.declaration,E.apiDecl(I.Q15,"FifteenFollowingAt"));
  const entry=E.apiDecl(src,"fifteen_following_reversed_h"),refine=E.apiDecl(src,"fifteen_refinement_reversed_h");
  eq("entry whole old first",F.rightSpineFields(entry.type,R.maskLeanPreservingLength)[0].text,"FifteenFollowingAt W P q h p g u v s");
  check("entry same U V true cells",entry.body.includes("true_uv_at W u v q (s + 1) hu hv cu cv uv vq room"));
  check("outgoing index explicit",entry.body.includes("have index : s + 1 + 1 = s + 2 := by omega"));
  eq("all six carry normalizations",(entry.body.match(/simpa only \[index\] using/g)||[]).length,6);
  check("both Q8 Q17 modes kept",entry.body.includes("Or.inl ⟨eight")&&entry.body.includes("Or.inr ⟨seventeen"));
  check("no new fixed UV equation",! /have .*(?:carry u|carry v).*=/m.test(entry.body));
  eq("refinement whole old first",F.rightSpineFields(refine.type,R.maskLeanPreservingLength)[0].text,"FifteenDepartureRefinement W P q h p g u v i j");
  check("same count and m n once",refine.body.includes("obtain ⟨m, n, data⟩ := old count positive bounded walk fifteen"));
  check("whole data before split",refine.body.indexOf("refine ⟨m, n, data, ?_⟩")<refine.body.indexOf("rcases data with"));
  check("original low literally retained",refine.body.includes("rcases outcome with low | continued\n  · exact Or.inl low"));
  check("whole following retained",refine.body.includes("exact Or.inr ⟨strict, following, supplied.2, transported.2⟩"));
  check("entry uses inherited next room",refine.body.includes("hu hv cu cv uv vq nextRoom following"));
  check("same before restriction",refine.body.includes("exact before s (by omega) last"));
  check("same j transport",refine.body.includes("(i + 2 * count + 1) j ctx hu hv cu cv uv vq")&&refine.body.includes("supplied.2 exited beforeNext"));
  eq("one generic Q15 call",(generic.body.match(/ten_phase_fifteen_departure W P/g)||[]).length,1);
  eq("one generic refinement call",(generic.body.match(/fifteen_refinement_reversed_h W P/g)||[]).length,1);
  eq("one c3ed raw call",(endpoint.body.match(/seventeen_fifteen_reversed_h_transport\s+L/g)||[]).length,1);
  eq("one Q15 raw call",(endpoint.body.match(/seventeen_fifteen_departure_transport\s+L/g)||[]).length,1);
  check("same original record for both calls",(endpoint.body.match(/L W P J a r u v q h p g b c e f old/g)||[]).length===2);
  check("old complete Q15 phase first",endpoint.body.includes("have oldData := fifteenParent.2 seventeen fifteen")&&endpoint.body.includes("refine ⟨oldData, ?_⟩"));
  check("same system",endpoint.body.includes("have system := old.1.1.1")&&endpoint.body.includes("endU, endV")&&endpoint.body.includes("mapU, mapV"));
  check("intrinsic room before call",endpoint.body.indexOf("have room : 3 + k < W")<endpoint.body.indexOf("fifteen_refinement_reversed_h W P"));
  check("same center supplied",endpoint.body.includes("have center := supplied.1.1"));
  check("exact supplied before/refinement projections",endpoint.body.includes("room exited supplied.1.2.2.1 supplied.2"));
  check("no new first exit or return selection",! /Nat\.find|least_existing_nat|growing_first_low_exit_by_center|growing_finite_run_or_exit|previous_columns/.test(masked));
  check("no private copied classifier",! /^private /m.test(src));
  eq("own public namespace open",(I.PUBLIC.match(/^open Direct196Nongrowth.TwoEntryReversedHFifteenComposition$/gm)||[]).length,1);
  eq("own full namespace open",(I.FULL.match(/^open Direct196Nongrowth.TwoEntryReversedHFifteenComposition$/gm)||[]).length,1);
  eq("source exact queries",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.public.map(d=>d.name));
  eq("Q15 peer binding",api.direct_imports[1].peer_decision,H.ident(I.Q15_PEER).git_blob);
  eq("parent source binding",api.direct_imports[0].source,H.ident(I.PARENT));
  eq("Q15 source binding",api.direct_imports[1].source,H.ident(I.Q15));
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  for(const[key,count]of[["PUBLIC","public"],["PARENT_FULL","parent"],["Q15_PUBLIC","q15"],["FULL","full"]])eq("parsed inventory "+key,inventory(I[key]),api.counts[count]);
  eq("source topic count",JSON.parse(I.TOPICS).count,26);
  for(const[k,v]of Object.entries(api.execution))eq("no execution "+k,v,0);
  check("native readiness remains false",api.scope.native_readiness===false);
  return {schema:"p196.392.reversed-h-fifteen.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
