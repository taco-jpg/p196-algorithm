function checkU17FifteenLong(H,E,R,X,F,I,M) {
  const checks=[],compact=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>500?{representation:typeof v==="string"?"UTF8_TEXT":"JSON",identity:H.ident(s),...(Array.isArray(v)?{items:v.length}:{})}:v;};
  const check=(name,pass,details=null)=>checks.push({name,pass:Boolean(pass),details});
  const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b),{actual:compact(a),expected:compact(b)});
  for(const[k,v]of Object.entries(M.inputs))eq("input identity "+k,H.ident(I[k]),v.identity);
  const src=I.SOURCE,api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
  const ds=[...src.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>E.apiDecl(src,m[1])),pub=ds.filter(x=>!x.declaration.startsWith("private ")),priv=ds.filter(x=>x.declaration.startsWith("private "));
  const query=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),fields=d=>F.rightSpineFields(d.body,R.maskLeanPreservingLength);
  eq("public names",pub.map(x=>x.name),["FifteenNineContinuationData","SeventeenFifteenLongData","seventeen_fifteen_long_phase"]);
  eq("private count",priv.length,23);
  eq("sole import",[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit"]);
  eq("options",[...src.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]);
  check("no unproved declaration or native tactic",!/\b(sorry|admit|axiom|native_decide)\b/.test(R.maskLeanPreservingLength(src)));
  for(const d of pub){const a=api.public.find(x=>x.name===d.name);check("public present "+d.name,!!a);for(const k of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])eq("public "+d.name+" "+k,a[k],d[k]);}
  for(const d of priv){const a=api.private.find(x=>x.name===d.name);check("private present "+d.name,!!a);for(const k of ["header","binders","type","args","arity","body","declaration"])eq("private "+d.name+" "+k,a[k],d[k]);}
  eq("public full requests",X(I.PUBLIC),pub.map(E.publicExample));
  eq("public query inventory",query(I.PUBLIC),pub.map(x=>x.qualified));
  check("public own namespace",I.PUBLIC.includes("open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase\n"));
  check("public parent namespace",I.PUBLIC.includes("open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit\n"));
  eq("whole parent request prefix",X(I.FULL).slice(0,X(I.PARENT_FULL).length),X(I.PARENT_FULL));
  eq("only full new requests appended",X(I.FULL).slice(X(I.PARENT_FULL).length),X(I.PUBLIC));
  eq("whole full query order",query(I.FULL),[...query(I.PARENT_FULL),...query(I.PUBLIC)]);
  eq("full API query list",query(I.FULL),api.full_query_inventory);
  eq("unique full query count",new Set(query(I.FULL)).size,291);
  const inventory=s=>{const bs=X(s);let argumentsCount=0;for(const[i,x]of bs.entries()){const d=E.apiDecl("namespace Count\n"+x.replace(/^example/,"theorem audit_"+i)+"\nend Count","audit_"+i);argumentsCount+=d.arity;}return{queries:query(s).length,arguments:argumentsCount,bodies:bs.filter(x=>/\brfl\b/.test(x)||x.slice(x.lastIndexOf(":= by")+5).trim().startsWith("constructor")).length};};
  for(const[key,kind]of [["PUBLIC","public"],["PARENT_FULL","parent"],["FULL","full"]])eq("complete inventory "+key,inventory(I[key]),api.counts[kind]);
  for(const u of api.used_public){const owner=I[u.owner_key],d=E.apiDecl(owner,u.name);eq("used owner "+u.name,H.ident(owner),u.source);for(const k of["qualified","namespace","header","binders","type","args","arity","body","declaration"])eq("used literal "+u.name+" "+k,u[k],d[k]);check("used full query "+u.name,query(I.FULL).includes(d.qualified));}
  for(const p of api.primitive_requests){check("primitive query "+p.qualified,query(I.FULL).includes(p.qualified));check("primitive full request "+p.qualified,I.FULL.includes(p.audit.type));}
  eq("add-only source before",inv.source_creation.before,"");eq("add-only source after",inv.source_creation.after,src);eq("add-only source identity",inv.source_creation.after_identity,H.ident(src));
  eq("thirteen private copies",inv.private_copies.length,13);
  for(const c of inv.private_copies){eq("private owner "+c.name,c.owner,H.ident(I.PARENT_SOURCE).git_blob);eq("private donor "+c.name,c.declaration,E.decl(I.PARENT_SOURCE,c.name));eq("private selected "+c.name,c.declaration,E.decl(src,c.name));}
  eq("public audit before",inv.public_audit_creation.before,"");eq("public audit after",inv.public_audit_creation.after,I.PUBLIC);eq("public audit identity",inv.public_audit_creation.after_identity,H.ident(I.PUBLIC));
  eq("full audit forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
  check("full prefix",I.FULL.startsWith(inv.full_audit.prefix));check("full suffix",I.FULL.endsWith(inv.full_audit.suffix));
  eq("full audit inverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
  eq("parent audit identity",inv.full_audit.before_identity,H.ident(I.PARENT_FULL));eq("new audit identity",inv.full_audit.after_identity,H.ident(I.FULL));eq("parent source unchanged",inv.unchanged_parent_source,H.ident(I.PARENT_SOURCE));
  const parentTheorem=E.apiDecl(I.PARENT_SOURCE,"seventeen_six_short_exit");
  eq("literal complete parent type",supply.parent_type,parentTheorem.type);
  check("whole parent conclusion first",pub[2].type.startsWith("("+parentTheorem.type+") ∧\n"));
  check("same parent application once",pub[2].body.includes("seventeen_six_short_exit L W P J a r u v q h p g b c e f old"));
  eq("same public arguments",pub[2].args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  eq("supply public arguments",supply.public_arguments,pub[2].args);
  check("internal A15 guard",pub[2].type.includes("(q 6 = 17 → a 6 = 15 →"));
  check("no new Actual/previous call",!/\b(previous_columns|retain_same_actual|orbit|Canonical)\b/.test(R.maskLeanPreservingLength(src)));
  const main=E.apiDecl(src,"fifteen_long_from_older"),room=E.apiDecl(src,"older_room"),same=E.apiDecl(src,"nine_continuation_from_system");
  eq("complete CarryData fields",fields(E.apiDecl(I.CORE,"EightSeventeenCarryData")),supply.carry_fields);
  eq("complete OlderData fields",fields(E.apiDecl(I.OUTER,"EightSeventeenOlderData")),supply.older_fields);
  eq("main37 destructure",F.proofTupleNames(main.body,"rcases old.1.1 with"),supply.carry_destructure);
  eq("main37 destructure length",supply.carry_destructure.length,37);
  eq("room carry prefix",F.proofTupleNames(room.body,"rcases old.1.1 with"),supply.room_carry_prefix);
  eq("room A4 exact slot",supply.room_carry_prefix[16],"a4");
  eq("full continuation fields",fields(pub[0]),supply.continuation_fields);
  eq("full long fields",fields(pub[1]),supply.long_fields);
  eq("continuation field count",fields(pub[0]).length,22);
  eq("long outer field count",fields(pub[1]).length,2);
  for(const text of["have aa := system.2.2.2.1","have widthNine : L = 9 := by omega","have center := aa.2.2.2.2 4 (by omega) (by omega)","rw [a4] at center"])check("center source "+text,room.body.includes(text));
  eq("true center owner",api.center.owner,"8a865176625283648a8a20dd2411ed77670eb0a2");
  check("full center clause",api.center.literal_complete_request.audit.type.includes("i = L - 1 - i → q i % 2 = 0"));
  check("internal room first",main.body.indexOf("have roomL := older_room")>=0&&main.body.indexOf("have roomL := older_room")<main.body.indexOf("nine_continuation_from_system"));
  check("ninth A map uses proven room",same.body.includes("actual_growing_cell L a 9 aa endA (by omega) roomL"));
  for(const text of[
    "simpa using before 4 (by omega)","simpa using before 5 (by omega)",
    "have g7 : g 7 = 9 := band7.1.1.1","have g8 : g 8 = 9 := band8.1.1.1",
    "GCell (a 7) (a 6) (r 7) (carry a 7) (carry a (L - 6))",
    "GCell (q 7) (q 6) (h 7) (carry q 7) (carry q (W - 6))",
    "GCell (a 8) (a 7) (r 8) (carry a 8) (carry a (L - 7))",
    "GCell (q 8) (q 7) (h 8) (carry q 8) (carry q (W - 7))",
    "GCell (a 9) (a 8) (r 9) (carry a 9) (carry a (L - 8))",
    "GCell (q 9) (q 8) (h 9) (carry q 9) (carry q (W - 8))",
    "five_six_eighth_impossible","following_zero_exit (h 8) (p 8) 9"
  ])check("actual same-row span "+text,src.includes(text));
  for(const text of["q 7 = 10","q 7 = 15","a 7 = 0","a 7 = 9","6 ≤ k","GrowingCoupledLowExit W P q h p g (3 + k)","∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)"])check("long conclusion literal "+text,pub[1].body.includes(text));
  check("Q8 high subarm excluded",same.body.includes("high_reflected_ninth_impossible")&&pub[0].body.startsWith("q 8 = 8 ∧"));
  check("changed H reflected cut explicit",pub[0].body.includes("carry h (P - 9) = 0"));
  check("ninth consequence conditional only",pub[0].body.includes("(GrowingCoupledNineAt W P q h p g 9 →"));
  check("both true R9 values retained",pub[0].body.includes("(r 9 = 9 ∨ r 9 = 14)"));
  check("Q9=1 survivor retained",pub[0].body.includes("q 9 = 1"));
  const high=E.apiDecl(src,"high_reflected_ninth_impossible"),low=E.apiDecl(src,"low_reflected_ninth_continuation");
  check("high contradiction same complete cells",high.header.includes("(rUpper : r ≤ 15)")&&high.header.includes("(rc : Cell r u 0 1 rl ri)")&&high.header.includes("(uc : Cell u v 1 1 ul ui)")&&high.header.includes("(vc : Cell v q 0 1 vl vi)"));
  check("low ninth true H inlet",low.header.includes("(hc : Cell h p 1 0 hl hi)"));
  check("low ninth true growing Q inlet",low.header.includes("(qc : GCell q 8 h 0 0 ql qb qi)"));
  check("Q9 predicate uses exact scalar result",same.body.includes("exact low_reflected_ninth_continuation"));
  check("no unconditional finite exit bound",!pub[1].body.includes("k ≤ 6"));
  const peer=JSON.parse(I.PARENT_PEER),receipt=JSON.parse(I.PARENT_PEER_RECEIPT);
  eq("parent peer source",peer.selected.source,H.ident(I.PARENT_SOURCE));eq("parent peer full audit",peer.selected.full,H.ident(I.PARENT_FULL));eq("parent peer receipt",receipt.decision,H.ident(I.PARENT_PEER));eq("parent peer scope",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("manual topic count",JSON.parse(I.TOPICS).count,27);for(const[k,v]of Object.entries(api.execution))eq("zero execution "+k,v,0);
  return{schema:"p196.392.u17-fifteen-long-phase.checks.v1",status:"DATA_AND_SOURCE_TEXT_ONLY",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
