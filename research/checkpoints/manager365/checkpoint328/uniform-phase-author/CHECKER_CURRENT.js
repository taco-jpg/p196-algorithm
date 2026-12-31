function checkU17PhaseTransport(H,E,R,X,F,I,M) {
  const checks=[];
  const compact=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>500?{identity:H.ident(s),representation:typeof v==="string"?"UTF8_TEXT":"JSON"}:v;};
  const check=(name,pass,details=null)=>checks.push({name,pass:Boolean(pass),details});
  const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b),{actual:compact(a),expected:compact(b)});
  for(const[k,v]of Object.entries(M.inputs))eq("input identity "+k,H.ident(I[k]),v.identity);
  const src=I.SOURCE,api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
  eq("selected source",api.selected.source,H.ident(src));
  eq("selected public",api.selected.public,H.ident(I.PUBLIC));
  eq("selected full",api.selected.full,H.ident(I.FULL));
  eq("literal direct imports",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase","import P196.Direct196Nongrowth.TwoEntryTenContinuationTransportCore"]);
  eq("public declaration count",api.public.length,10);
  eq("private declaration count",api.private.length,15);
  eq("public ordered argument total",api.public.reduce((s,d)=>s+d.arity,0),142);
  eq("public definition bodies",api.public.filter(d=>d.kind==="def").length,6);
  const pubs=X(I.PUBLIC),full=X(I.FULL),old=X(I.PARENT_FULL);
  const pq=[...I.PUBLIC.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  const fq=[...I.FULL.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  const oq=[...I.PARENT_FULL.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  eq("public full assertion count",pubs.length,10);
  eq("parent full assertion count",old.length,291);
  eq("full assertion count",full.length,301);
  eq("query count",fq.length,301);
  eq("whole full query inventory",fq,api.full_query_inventory);
  for(let i=0;i<old.length;i++){eq("inherited full assertion "+i,full[i],old[i]);eq("inherited exact query "+i,fq[i],oq[i]);}
  for(let i=0;i<api.public.length;i++){
    const expected=api.public[i],actual=E.apiDecl(src,expected.name);
    for(const k of["header","binders","type","args","arity","body","declaration","qualified"])eq("public "+expected.name+" "+k,actual[k],expected[k]);
    eq("public literal assertion "+expected.name,pubs[i],E.publicExample(actual));
    eq("public exact request metadata "+expected.name,expected.audit_request,E.publicExample(actual));
    eq("public exact query "+expected.name,pq[i],actual.qualified);
    eq("appended full assertion "+expected.name,full[old.length+i],pubs[i]);
    eq("appended full query "+expected.name,fq[old.length+i],pq[i]);
  }
  for(const expected of api.private){const actual=E.apiDecl(src,expected.name);for(const k of["header","binders","type","args","arity","body","declaration"])eq("private "+expected.name+" "+k,actual[k],expected[k]);}
  for(const expected of api.used_public){
    const actual=E.apiDecl(I[expected.input],expected.name);
    eq("owner identity "+expected.name,H.ident(I[expected.input]),expected.source_identity);
    for(const k of["header","binders","type","args","arity","body","declaration","qualified"])eq("used owner "+expected.name+" "+k,actual[k],expected[k]);
  }
  for(const expected of api.copied_private){eq("private copy parent "+expected.name,E.decl(I.PARENT_SOURCE,expected.name),expected.declaration);eq("private copy candidate "+expected.name,E.decl(src,expected.name),expected.declaration);eq("private copy owner "+expected.name,H.ident(I.PARENT_SOURCE),expected.owner);}
  for(const expected of api.prior_art){const actual=E.apiDecl(I.PRIOR_TRANSPORT,expected.name);for(const k of["header","type","body","declaration","args"])eq("prior scope "+expected.name+" "+k,actual[k],expected[k]);}
  const parts=inv.full_audit;
  eq("full forward inverse",parts.prefix+I.PARENT_FULL+parts.suffix,I.FULL);
  eq("full reverse inverse",I.FULL.slice(parts.prefix.length,I.FULL.length-parts.suffix.length),I.PARENT_FULL);
  eq("source creation before",inv.source_creation.before,"");eq("source creation exact",inv.source_creation.after,src);
  eq("public creation exact",inv.public_audit_creation.after,I.PUBLIC);
  eq("unchanged selected parent source",H.ident(I.PARENT_SOURCE),inv.unchanged_parent_source);
  eq("unchanged historical parent API",H.ident(I.PARENT_API),inv.unchanged_parent_api);
  const parent=E.apiDecl(I.PARENT_SOURCE,"seventeen_fifteen_long_phase"),endpoint=E.apiDecl(src,"seventeen_fifteen_variable_transport");
  eq("literal17 binders",endpoint.binders,parent.binders);eq("literal17 ordered arguments",endpoint.args,parent.args);
  eq("supply17 ordered arguments",supply.public_arguments,parent.args);eq("supply complete parent type",supply.parent_type,parent.type);
  eq("supply endpoint type",supply.endpoint_type,endpoint.type);check("whole parent first",endpoint.type.startsWith("("+parent.type+") ∧"));
  eq("single parent endpoint application",(endpoint.body.match(/seventeen_fifteen_long_phase L W P J a r u v q h p g b c e f old/g)||[]).length,1);
  check("SAME system route",endpoint.body.includes("have system := old.1.1.1"));
  check("internally selected phase",endpoint.body.includes("TenCarryPhaseAt W P q h p g u v 7 1 0"));
  check("same original k",endpoint.body.includes("ten_phase_to_existing_exit W P q h p g u v 7 (3 + k) 1 0"));
  check("same before record",endpoint.body.includes("before (s - 3)"));
  for(const d of api.public.filter(d=>d.kind==="def"))eq("complete predicate spine "+d.name,F.rightSpineFields(d.body,R.maskLeanPreservingLength),supply.new_fields[d.name]);
  eq("complete system fields",F.rightSpineFields(E.apiDecl(I.ENTRY,"EightEntrySystem").body,R.maskLeanPreservingLength),supply.system_fields);
  eq("complete parent long fields",F.rightSpineFields(E.apiDecl(I.PARENT_SOURCE,"SeventeenFifteenLongData").body,R.maskLeanPreservingLength),supply.parent_long_fields);
  const phase=E.apiDecl(src,"TenCarryPhaseAt").body;
  for(const text of["m ≤ 1","n ≤ 1","u i = 2 + 10 * m + 5 * n","v i = 4 + 10 * n","q i = 10","carry u (i + 1) = m","carry u (W - (i + 1)) = 0","carry v (i + 1) = n","carry v (W - (i + 1)) = 1","carry q (i + 1) = 1","carry q (W - i) = 1"])check("true phase field "+text,phase.includes(text));
  const middle=E.apiDecl(src,"TenPhaseMiddleAt").body;
  for(const text of["FlatNineAt","GrowingCoupledNineAt","v j + n = 14","u j + (m + n + 1) / 2 = 7","carry u (W - (j + 1)) = (m + n) % 2","carry v (W - (j + 1)) = n","v j = 18","u j + m = 9","carry u (W - (j + 1)) = m","carry v (W - (j + 1)) + n = 1"])check("correlated middle field "+text,middle.includes(text));
  const returned=E.apiDecl(src,"TenPhaseReturnAt").body;
  check("eight renewal",returned.includes("j ((m + n) % 2) n"));check("seventeen renewal",returned.includes("j m (1 - n)"));
  const exitBody=E.apiDecl(src,"TenPhaseExitData").body;
  for(const text of["GrowingCoupledLowExit W P q h p g j","∀ s, i ≤ s → s < j","0 < count","i + 2 * count ≤ j","q (i + 2 * count) ≠ 10","TenPhaseWalk","i + 2 * count = j","i + 2 * count < j"])check("same exit field "+text,exitBody.includes(text));
  for(const q of[1,6,9,15,18])check("departure coefficient "+q,exitBody.includes("q (i + 2 * count) = "+q));
  const returnProof=E.apiDecl(src,"ten_phase_return").body;
  check("carry normalization",returnProof.includes("rw [twice] at ul vl hl hb pl pb alternatives"));
  check("conditional true Q10 return",returnProof.includes("intro q10"));
  check("actual reflected phase labels",returnProof.includes("(carry u (W - j)) (carry v (W - j))"));
  const finite=E.apiDecl(src,"ten_phase_to_existing_exit").body;
  for(const text of["least_existing_nat","minimal t ht candidate","phase_reaches","q (i + 2 * count) ≠ 10","walk (count - 1)"])check("minimal same-history construction "+text,finite.includes(text));
  const least=E.apiDecl(src,"least_existing_nat").body;
  for(const text of["induction bound with","by_cases earlier : ∃ n, n ≤ bound ∧ p n","exact earlier ⟨t, by omega, pt⟩"])check("bounded core minimum "+text,least.includes(text));
  const center=E.apiDecl(src,"supplied_exit_center_bound").body;
  for(const text of["before (W / 2 - 3)","P = 2 * (W / 2) + 1 ∨ P = 2 * (W / 2) + 2","nine_state_not_at_center"])check("true center supply "+text,center.includes(text));
  for(const name of["PUBLIC","FULL"]){check("new namespace scope "+name,I[name].includes("open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"));check("FlatNine owner scope "+name,I[name].includes("open Direct196Nongrowth.TwoEntryTenContinuationTransportCore"));}
  eq("source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no proof escape",!(/\b(sorry|admit|axiom|unsafe)\b/.test(R.maskLeanPreservingLength(src))));
  check("no native evaluation",!(/\b(native_decide|run_tac|#eval)\b/.test(src)));
  check("no selected by_contra",!(/\bby_contra\b/.test(src)));
  check("no selected Nat.find",!(/Nat\.find/.test(src)));
  check("no selected parent by_contra",!(/\bby_contra\b/.test(I.PARENT_SOURCE)));
  check("no selected direct donor by_contra",!(/\bby_contra\b/.test(I.DIRECT_TRANSPORT)));
  eq("source local query count",(src.match(/^#print axioms /gm)||[]).length,10);
  eq("full inventory counts",api.counts,{public:{queries:10,arguments:142,bodies:6},parent:{queries:291,arguments:2342,bodies:161},full:{queries:301,arguments:2484,bodies:167}});
  eq("no extra caller premise",supply.no_extra_caller_input,true);
  eq("zero execution",Object.values(api.execution).every(v=>v===0),true);
  eq("source-only status",api.status,"SOURCE_ONLY_UNCOMPILED");
  const guards=JSON.parse(I.GUARD_CORRECTION);
  for(const [label,record,original,current]of[["parent",guards.parent,I.PARENT_ORIGINAL,I.PARENT_SOURCE],["child",guards.child,I.ORIGINAL,I.INTERMEDIATE]]){
    let forward=original;
    for(const p of record.patches){const at=forward.indexOf(p.before);check(label+" guard forward span",at>=0);forward=forward.slice(0,at)+p.after+forward.slice(at+p.before.length);}
    eq(label+" guard whole forward",forward,current);
    let inverse=current;
    for(const p of [...record.patches].reverse()){const at=inverse.lastIndexOf(p.after);check(label+" guard inverse span",at>=0);inverse=inverse.slice(0,at)+p.before+inverse.slice(at+p.after.length);}
    eq(label+" guard whole inverse",inverse,original);
    for(const d of record.unchanged_interfaces){const a=E.apiDecl(original,d.name),b=E.apiDecl(current,d.name);eq(label+" guard header "+d.name,a.header,b.header);eq(label+" guard type "+d.name,a.type,b.type);if(a.kind==="def")eq(label+" guard definition "+d.name,a.body,b.body);}
  }
  const minimum=JSON.parse(I.MINIMUM_CORRECTION);
  let minimumForward=I.INTERMEDIATE;
  for(const p of minimum.patches){check("minimum forward span "+p.label,minimumForward.split(p.before).length===2);minimumForward=minimumForward.replace(p.before,p.after);}
  eq("minimum whole forward",minimumForward,src);
  let minimumInverse=src;
  for(const p of [...minimum.patches].reverse()){check("minimum inverse span "+p.label,minimumInverse.split(p.after).length===2);minimumInverse=minimumInverse.replace(p.after,p.before);}
  eq("minimum whole inverse",minimumInverse,I.INTERMEDIATE);
  for(const d of api.public){eq("corrections preserve original public header "+d.name,E.apiDecl(I.ORIGINAL,d.name).header,d.header);if(d.kind==="def")eq("corrections preserve original public body "+d.name,E.apiDecl(I.ORIGINAL,d.name).body,d.body);}
  return {schema:"p196.392.u17-phase-transport.checks.v1",scope:"PURE_JS_TEXT_DATA_IDENTITY_ONLY_NOT_LEAN_ELABORATION",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}