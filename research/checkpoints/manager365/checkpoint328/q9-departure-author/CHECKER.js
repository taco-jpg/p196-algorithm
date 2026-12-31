function checkU17NineDeparture(H,E,R,X,F,I,M) {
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
  eq("one exact direct project import",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"]);
  eq("source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no new admitted axiom or placeholder",!/(^|\n)\s*(axiom|sorry)\b|\badmit\b/.test(masked));
  check("no unavailable by_contra or Nat.find",! /\bby_contra\b|\bNat\.find(?:_spec|_min')?\b/.test(masked));
  check("no new actual predecessor supplier",! /previous_columns|canonical_step_digits|actual_two_fourteen/.test(masked));
  eq("public query count",api.public.length,7);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),86);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,4);
  eq("private declaration count",api.private.length,9);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,7);eq("parent full assertion count",old.length,301);eq("full assertion count",full.length,308);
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
  for(const d of api.copied_private){eq("literal private donor "+d.name,E.decl(src,d.name),E.decl(I.PARENT,d.name));eq("exact private donor record "+d.name,d.declaration,E.decl(I.PARENT,d.name));eq("private donor source "+d.name,d.owner,H.ident(I.PARENT));}
  eq("full audit forward inverse",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
  eq("full audit backward inverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
  eq("new source creation",inv.source_creation.added_body,src);
  eq("new public audit creation",inv.public_audit_creation.added_body,I.PUBLIC);
  eq("inverse source identity",inv.source_creation.after_identity,H.ident(src));
  eq("inverse full identity",inv.full_audit.after_identity,H.ident(I.FULL));
  const generic=E.apiDecl(src,"ten_phase_to_existing_exit_with_nine"),oldGeneric=E.apiDecl(I.PARENT,"ten_phase_to_existing_exit");
  const endpoint=E.apiDecl(src,"seventeen_fifteen_nine_departure"),oldEndpoint=E.apiDecl(I.PARENT,"seventeen_fifteen_variable_transport");
  eq("unchanged generic24 binders",generic.binders,oldGeneric.binders);
  eq("unchanged supplied17 binders",endpoint.binders,oldEndpoint.binders);
  eq("whole generic result first",F.rightSpineFields(generic.type,R.maskLeanPreservingLength)[0].text,"("+oldGeneric.type+")");
  eq("whole supplied result first",F.rightSpineFields(endpoint.type,R.maskLeanPreservingLength)[0].text,"("+oldEndpoint.type+")");
  eq("one generic parent application",(generic.body.match(/\bten_phase_to_existing_exit W/g)||[]).length,1);
  eq("one supplied parent application",(endpoint.body.match(/\bseventeen_fifteen_variable_transport L/g)||[]).length,1);
  check("same context from original system",endpoint.body.includes("have system := old.1.1.1")&&endpoint.body.includes(":= system.2.2.1"));
  check("room derived from old center bound",endpoint.body.includes("have bound := supplied.1")&&endpoint.body.includes("ctx room supplied.2"));
  eq("supply old endpoint",supply.parent_endpoint,oldEndpoint.type);
  eq("supply new endpoint",supply.new_endpoint,endpoint.type);
  eq("supply public arguments",supply.public_arguments,api.public.map(d=>({name:d.name,args:d.args,arity:d.arity})));
  eq("system full body",supply.system_body,E.apiDecl(I.ENTRY,"EightEntrySystem").body);
  eq("system full fields",supply.system_fields,F.rightSpineFields(supply.system_body,R.maskLeanPreservingLength));
  for(const d of api.public.filter(d=>d.kind==="def"))eq("predicate complete spine "+d.name,F.rightSpineFields(d.body,R.maskLeanPreservingLength),supply.new_predicate_fields.find(x=>x.name===d.name).fields);
  const take=E.apiDecl(src,"ten_phase_nine_departure_to_existing_exit").body;
  check("same last middle from existing walk",take.includes("walk (count - 1) (by omega)")&&take.includes("i + 2 * (count - 1) + 1 = s - 1"));
  check("at-exit contradiction precedes second map",take.indexOf("have interior : s < j")<take.indexOf("nine_departure_following")&&take.includes("exited.1.1.1"));
  check("same before record determines exact exit",take.includes("before (s + 1)")&&take.includes("have exactExit : j = s + 1"));
  check("no least-exit reselection",! /Nat\.find|least_existing_nat|growing_first_low_exit_by_center|growing_finite_run_or_exit/.test(take));
  const dep=E.apiDecl(src,"middle_nine_departure").body,fol=E.apiDecl(src,"nine_departure_following").body;
  eq("true departure port tuple",F.proofTupleNames(dep,"exact ⟨",true),["previous8","nine","h17","p14","g9","qin0","qouter0","ql0","qb0","qi0","hl1","hb0","pl1","pb1","growing"]);
  eq("true following port tuple",F.proofTupleNames(fol,"exact ⟨",true),["retained","q0","h9","p9","g0","qout0","qback0","hout1","hinner0","pout1","pinner1","exited"]);
  check("guard domain from previous full band",dep.includes("nine_band_step P g (s - 1)")&&dep.includes("g s = 9 ∨ g s ≤ 4"));
  check("complete departure band enrichment",dep.includes("nine_coupled_at P h p g s")&&dep.includes("growing_nine_at W P q h p g s"));
  check("complete following low-exit enrichment",fol.includes("low_exit_coupled P h p g (s + 1)")&&fol.includes("growing_low_exit W P q h p g (s + 1)"));
  check("explicit double-addition carry normalization",fol.includes("have twice : s + 1 + 1 = s + 2")&&fol.includes("rw [twice] at qout0 hout1 hinner0 pout1 pinner1"));
  const scalar=E.apiDecl(src,"nine_departure_cells").body,next=E.apiDecl(src,"nine_following_cells").body;
  check("departure covers both prior modes",scalar.includes("previous8")&&scalar.includes("previous17")&&scalar.includes("have hUpper : h ≤ 8"));
  check("symbolic following covers low nine high",next.includes("by_cases small : x ≤ 8")&&next.includes("x = 9 ∨ 10 ≤ x"));
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  eq("full inventory",api.counts,{public:{queries:7,arguments:86,bodies:4},parent:{queries:301,arguments:2484,bodies:167},full:{queries:308,arguments:2570,bodies:171}});
  eq("public parsed inventory",inventory(I.PUBLIC),api.counts.public);eq("parent parsed inventory",inventory(I.PARENT_FULL),api.counts.parent);eq("full parsed inventory",inventory(I.FULL),api.counts.full);
  const arg=JSON.parse(I.ARGUMENT),dec=JSON.parse(I.DECOMPOSITION),topics=JSON.parse(I.TOPICS);
  eq("five departures retained in ranked decomposition",dec.ranking.map(x=>x.q),[9,18,15,6,1]);
  eq("four other departures retained",arg.residual.other_departures,[1,6,15,18]);
  eq("manual source topic count",topics.count,33);
  for(const[k,v]of Object.entries(arg.execution))eq("no execution "+k,v,0);
  check("native readiness remains false",api.scope.native_readiness_of_prior_cone===false);
  return {schema:"p196.392.u17-nine-departure.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
