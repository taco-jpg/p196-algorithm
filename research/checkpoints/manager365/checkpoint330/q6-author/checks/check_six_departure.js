function checkU17SixDeparture(H,E,R,X,F,I,M) {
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
  eq("public query count",api.public.length,9);
  eq("public argument count",api.public.reduce((s,d)=>s+d.arity,0),117);
  eq("public definition count",api.public.filter(d=>d.kind==="def").length,6);
  eq("private declaration count",api.private.length,17);
  const pub=X(I.PUBLIC),old=X(I.PARENT_FULL),full=X(I.FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("public full assertion count",pub.length,9);eq("parent full assertion count",old.length,301);eq("full assertion count",full.length,310);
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
  const generic=E.apiDecl(src,"ten_phase_with_six_departures"),oldGeneric=E.apiDecl(I.PARENT,"ten_phase_to_existing_exit");
  const endpoint=E.apiDecl(src,"seventeen_fifteen_six_departure"),oldEndpoint=E.apiDecl(I.PARENT,"seventeen_fifteen_variable_transport");
  eq("unchanged generic24 binders",generic.binders,oldGeneric.binders);
  eq("unchanged supplied17 binders",endpoint.binders,oldEndpoint.binders);
  eq("whole generic result first",F.rightSpineFields(generic.type,R.maskLeanPreservingLength)[0].text,"("+oldGeneric.type+")");
  eq("whole supplied result first",F.rightSpineFields(endpoint.type,R.maskLeanPreservingLength)[0].text,"("+oldEndpoint.type+")");
  eq("one generic parent application",(generic.body.match(/\bten_phase_to_existing_exit W/g)||[]).length,1);
  eq("one supplied parent application",(endpoint.body.match(/\bseventeen_fifteen_variable_transport\s+L/g)||[]).length,1);
  check("same system destructure",endpoint.body.includes("have system := old.1.1.1")&&endpoint.body.includes("endU, endV")&&endpoint.body.includes("mapU, mapV"));
  check("room from complete selected center result",endpoint.body.includes("have selected := phaseData k hk exited before ten")&&endpoint.body.includes("ctx au av endU endV mapU mapV (by omega) selected.2"));
  eq("supply old endpoint",supply.parent_endpoint,oldEndpoint.type);
  eq("supply new endpoint",supply.new_endpoint,endpoint.type);
  eq("supply public arguments",supply.public_arguments,api.public.map(d=>({name:d.name,args:d.args,arity:d.arity})));
  eq("system full body",supply.system_body,E.apiDecl(I.ENTRY,"EightEntrySystem").body);
  eq("system full fields",supply.system_fields,F.rightSpineFields(supply.system_body,R.maskLeanPreservingLength));
  for(const d of api.public.filter(d=>d.kind==="def")){
    const f=supply.new_predicate_fields.find(x=>x.name===d.name);
    eq("predicate full body "+d.name,f.body,d.body);
    eq("predicate complete spine "+d.name,F.rightSpineFields(d.body,R.maskLeanPreservingLength),f.fields);
  }
  eq("public own namespace open",(I.PUBLIC.match(/^open Direct196Nongrowth.TwoEntryTenSixDepartureTransition$/gm)||[]).length,1);
  eq("full own namespace open",(I.FULL.match(/^open Direct196Nongrowth.TwoEntryTenSixDepartureTransition$/gm)||[]).length,1);
  eq("source exact axiom requests",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.public.map(d=>d.name));
  const take=E.apiDecl(src,"ten_phase_six_departure").body;
  check("same last middle from walk",take.includes("walk (count - 1) (by omega)")&&take.includes("i + 2 * (count - 1) + 1 = s - 1"));
  check("whole data first",take.startsWith("by\n  refine ⟨data, ?_⟩"));
  check("first room before first following cell",take.indexOf("have sBefore : s < j")<take.indexOf("actual_growing_cell W q (s + 1)"));
  check("return room before bad or return map",take.indexOf("have returnRoom : s + 2 < W")<take.indexOf("six_middle_return W")&&take.indexOf("have returnRoom : s + 2 < W")<take.indexOf("actual_nine_after_six_impossible W"));
  check("final gap after real return map",take.indexOf("have returned := six_middle_return")<take.indexOf("have gap : s + 3 ≤ j"));
  check("same before record exact low exit",take.includes("before (s + 1) first")&&take.includes("have same : j = s + 1")&&take.includes("Or.inl ⟨same, exited"));
  check("no exit or minimum reselection",! /Nat\.find|least_existing_nat|growing_first_low_exit_by_center|growing_finite_run_or_exit/.test(take));
  const dep=E.apiDecl(src,"middle_six_departure").body,ret=E.apiDecl(src,"six_middle_return").body,bad=E.apiDecl(src,"actual_nine_after_six_impossible").body;
  eq("departure21 true fields",F.proofTupleNames(dep,"exact ⟨",true),["six","h14","p9","growing","ul","vl","uValue","vValue","ulNext","ubNext","vlNext","vbNext","ql0","qb0","hl1","hb1","pl0","pb1","mb","nb","phase"]);
  check("departure Q next reflected not fixed",!E.apiDecl(src,"SixDepartureAt").body.includes("carry q (W - (s + 1)) ="));
  check("actual U V reflected parameters",take.includes("(carry u (W - s)) (carry v (W - s))"));
  check("continued H outlet1/0",E.apiDecl(src,"SixMiddleAt").body.includes("carry h (j + 1) = 1 ∧ carry h (P - (j + 1)) = 0"));
  check("returned H outlet1/0",E.apiDecl(src,"SixReturnAt").body.includes("carry h (j + 1) = 1 ∧ carry h (P - (j + 1)) = 0"));
  check("no old-phase cast in new return",! /FlatNineAt|TenCarryPhaseAt/.test(E.apiDecl(src,"SixReturnAt").body));
  check("full guard at departure",dep.includes("nine_band_step P g (s - 1)")&&dep.includes("band"));
  check("full guard at return",ret.includes("nine_band_step P g (s - 1)")&&ret.includes("g s = 9 ∨ g s ≤ 4"));
  check("bad Q9 true shifted outer1",bad.includes("previous, q9, ql0, qb1")&&bad.includes("pl1, pb1"));
  check("all returned U V branches",ret.includes("one_uv_cells")&&ret.includes("phase_uv_return")&&ret.includes("carry u (W - s)")&&ret.includes("carry v (W - s)"));
  const hp=E.decl(src,"h_one_one_p_zero_one_domain");
  eq("shared H P complete donor",hp,E.decl(I.SHARED_HP_DONOR,"h_one_one_p_zero_one_domain"));
  eq("shared H P API body",hp,api.shared_private.declaration);
  eq("one shared H P helper call",(E.apiDecl(src,"following_six_cells").body.match(/h_one_one_p_zero_one_domain h p g/g)||[]).length,1);
  eq("Q1 donor Cell same",E.decl(src,"Cell"),E.decl(I.Q1_DONOR,"Cell"));
  eq("preserved partial identity",inv.partial_successor.before_identity,H.ident(I.PARTIAL));
  eq("selected partial successor identity",inv.partial_successor.after_identity,H.ident(src));
  let forward=I.PARTIAL;
  for(let i=0;i<inv.partial_successor.edits.length;i++){const e=inv.partial_successor.edits[i];eq("partial forward context "+i,forward.slice(e.offset_utf16,e.offset_utf16+e.before.length),e.before);forward=forward.slice(0,e.offset_utf16)+e.after+forward.slice(e.offset_utf16+e.before.length);}
  eq("partial full forward",forward,src);
  let reverse=src;
  for(const[i,e]of inv.partial_successor.edits.map((e,i)=>[i,e]).reverse()){eq("partial inverse context "+i,reverse.slice(e.offset_utf16,e.offset_utf16+e.after.length),e.after);reverse=reverse.slice(0,e.offset_utf16)+e.before+reverse.slice(e.offset_utf16+e.after.length);}
  eq("partial full reverse",reverse,I.PARTIAL);
  for(const n of["SixDepartureAt","SixMiddleAt","SixReturnAt","SixDepartureData","SixDepartureRestriction"]){const a=E.apiDecl(src,n),b=E.apiDecl(I.PARTIAL,n);eq("partial predicate header literal "+n,a.header,b.header);eq("partial predicate body literal "+n,a.body,b.body);}
  eq("following scalar full header preserved",E.apiDecl(src,"following_six_cells").header,E.apiDecl(I.PARTIAL,"following_six_cells").header);
  const inventory=s=>{const bs=X(s);return {queries:(s.match(/^#print axioms /gm)||[]).length,arguments:bs.reduce((n,b,i)=>n+E.apiDecl("namespace Audit\n"+b.replace(/^example\b/,"theorem audit_"+i)+"\nend Audit\n","audit_"+i).arity,0),bodies:bs.filter(x=>/\brfl\b/.test(x)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x)).length};};
  eq("full inventory",api.counts,{public:{queries:9,arguments:117,bodies:6},parent:{queries:301,arguments:2484,bodies:167},full:{queries:310,arguments:2601,bodies:173}});
  eq("public parsed inventory",inventory(I.PUBLIC),api.counts.public);
  eq("parent parsed inventory",inventory(I.PARENT_FULL),api.counts.parent);
  eq("full parsed inventory",inventory(I.FULL),api.counts.full);
  const topics=JSON.parse(I.TOPICS),history=JSON.parse(I.HISTORY);
  eq("manual source topic count",topics.count,35);
  for(const[k,v]of Object.entries(api.execution))eq("no execution "+k,v,0);
  check("native readiness remains false",api.scope.native_readiness===false);
  check("room proposal correction retained",history.room_order_correction.accepted===true&&history.room_order_correction.source_native_failure===false);
  return {schema:"p196.392.u17-six-departure.check-report.v1",scope:"PURE_JS_DATA_SOURCE_API_INVERSE_NO_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
