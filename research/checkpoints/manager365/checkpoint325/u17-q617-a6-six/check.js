function checkU17SixShortExit(H,E,R,X,F,I,M) {
  const checks=[];
  const compact=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>500?{representation:typeof v==="string"?"UTF8_TEXT":"JSON",identity:H.ident(s),...(Array.isArray(v)?{items:v.length}:{})}:v;};
  const check=(name,pass,details=null)=>checks.push({name,pass:Boolean(pass),details});
  const eq=(name,actual,expected)=>check(name,JSON.stringify(actual)===JSON.stringify(expected),{actual:compact(actual),expected:compact(expected)});
  for(const [key,pin] of Object.entries(M.inputs))eq("input identity "+key,H.ident(I[key]),pin.identity);
  const src=I.SOURCE,api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
  const ds=[...src.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>E.apiDecl(src,m[1]));
  const pub=ds.filter(d=>!d.declaration.startsWith("private ")),priv=ds.filter(d=>d.declaration.startsWith("private "));
  const query=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  const fields=d=>F.rightSpineFields(d.body,R.maskLeanPreservingLength);
  eq("exact public names",pub.map(x=>x.name),["SeventeenSixExitData","seventeen_six_short_exit"]);
  eq("exact private count",priv.length,22);
  eq("sole direct import",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenShortExit"]);
  eq("options",[...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
  check("no unproved declaration or native tactic",!/\b(sorry|admit|axiom|native_decide)\b/.test(R.maskLeanPreservingLength(src)));
  for(const d of pub) {
    const a=api.public.find(x=>x.name===d.name);check("public present "+d.name,!!a);
    for(const k of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])eq("public "+d.name+" "+k,a[k],d[k]);
  }
  for(const d of priv) {
    const a=api.private.find(x=>x.name===d.name);check("private present "+d.name,!!a);
    for(const k of ["header","binders","type","args","arity","body","declaration"])eq("private "+d.name+" "+k,a[k],d[k]);
  }
  eq("public full assertion bodies",X(I.PUBLIC),pub.map(E.publicExample));
  eq("public full queries",query(I.PUBLIC),pub.map(d=>d.qualified));
  check("public own namespace open",I.PUBLIC.includes("open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit\n"));
  check("public parent namespace open",I.PUBLIC.includes("open Direct196Nongrowth.TwoEntryTenSeventeenShortExit\n"));
  eq("full ordered queries",query(I.FULL),[...query(I.PARENT_FULL),...query(I.PUBLIC)]);
  eq("full query API",query(I.FULL),api.full_query_inventory);
  eq("full unique queries",new Set(query(I.FULL)).size,288);
  const oldBlocks=X(I.PARENT_FULL),fullBlocks=X(I.FULL);
  eq("all parent assertions literal",fullBlocks.slice(0,oldBlocks.length),oldBlocks);
  eq("only public assertions appended",fullBlocks.slice(oldBlocks.length),X(I.PUBLIC));
  const inventory=s=>{const blocks=X(s);let args=0;for(const [i,x]of blocks.entries()){const d=E.apiDecl("namespace Count\n"+x.replace(/^example/,"theorem audit_"+i)+"\nend Count","audit_"+i);args+=d.arity;}return{queries:query(s).length,arguments:args,bodies:blocks.filter(x=>/\brfl\b/.test(x)||x.slice(x.lastIndexOf(":= by")+5).trim().startsWith("constructor")).length};};
  for(const [key,kind]of [["PUBLIC","public"],["PARENT_FULL","parent"],["FULL","full"]])eq("full inventory "+key,inventory(I[key]),api.counts[kind]);
  for(const u of api.used_public) {
    const owner=I[u.owner_key],d=E.apiDecl(owner,u.name);
    eq("used owner identity "+u.name,H.ident(owner),u.source);
    for(const k of ["qualified","namespace","header","binders","type","args","arity","body","declaration"])eq("used complete "+u.name+" "+k,u[k],d[k]);
    check("used full query "+u.name,query(I.FULL).includes(d.qualified));
  }
  for(const p of api.primitive_requests) {
    check("primitive complete query "+p.qualified,query(I.FULL).includes(p.qualified));
    check("primitive complete request "+p.qualified,I.FULL.includes(p.audit.type));
  }
  eq("source creation before",inv.source_creation.before,"");
  eq("source creation after",inv.source_creation.after,src);
  eq("source creation identity",inv.source_creation.after_identity,H.ident(src));
  for(const c of inv.private_copies) {
    eq("private owner "+c.name,c.owner,H.ident(I.PARENT_SOURCE).git_blob);
    eq("private donor body "+c.name,c.declaration,E.decl(I.PARENT_SOURCE,c.name));
    eq("private copied body "+c.name,c.declaration,E.decl(src,c.name));
  }
  eq("twelve literal private copies",inv.private_copies.length,12);
  const d=inv.partial_extension;
  eq("partial identity",H.ident(I.PARTIAL),d.before_identity);
  eq("partial old span",I.PARTIAL.slice(d.offset,d.offset+d.before.length),d.before);
  eq("partial forward",I.PARTIAL.slice(0,d.offset)+d.after+I.PARTIAL.slice(d.offset+d.before.length),src);
  eq("partial new span",src.slice(d.offset,d.offset+d.after.length),d.after);
  eq("partial inverse",src.slice(0,d.offset)+d.before+src.slice(d.offset+d.after.length),I.PARTIAL);
  const oldNames=[...I.PARTIAL.matchAll(/^private (?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  eq("partial declaration count",oldNames.length,20);
  for(const n of oldNames)eq("partial declaration retained "+n,E.decl(I.PARTIAL,n),E.decl(src,n));
  eq("public audit creation before",inv.public_audit_creation.before,"");
  eq("public audit creation after",inv.public_audit_creation.after,I.PUBLIC);
  eq("public audit identity",inv.public_audit_creation.after_identity,H.ident(I.PUBLIC));
  eq("full audit forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
  check("full prefix present",I.FULL.startsWith(inv.full_audit.prefix));
  check("full suffix present",I.FULL.endsWith(inv.full_audit.suffix));
  eq("full audit inverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
  eq("full parent identity",inv.full_audit.before_identity,H.ident(I.PARENT_FULL));
  eq("full selected identity",inv.full_audit.after_identity,H.ident(I.FULL));
  const older=E.apiDecl(I.OUTER,"EightSeventeenOlderData"),carry=E.apiDecl(I.CORE,"EightSeventeenCarryData");
  eq("whole OlderData fields",fields(older),supply.complete_parent_fields);
  eq("whole CarryData fields",fields(carry),supply.carry_fields);
  eq("whole new predicate fields",fields(pub[0]),supply.new_fields);
  eq("OlderData field count",fields(older).length,33);eq("CarryData field count",fields(carry).length,37);eq("new field count",fields(pub[0]).length,28);
  const main=E.apiDecl(src,"six_exit_from_older"),bound=E.apiDecl(src,"older_six_eighth_bound");
  eq("main carry destructure",F.proofTupleNames(main.body,"rcases old.1.1 with"),supply.carry_destructure);
  eq("older helper destructure",F.proofTupleNames(bound.body,"rcases old with"),supply.older_destructure);
  eq("center carry prefix",F.proofTupleNames(bound.body,"rcases base.1 with"),supply.bound_carry_prefix);
  eq("main carry destructure length",supply.carry_destructure.length,37);
  eq("older helper destructure length",supply.older_destructure.length,33);
  eq("center a4 exact position",supply.bound_carry_prefix[16],"a4");
  eq("center prefix tail",supply.bound_carry_prefix[17],"_rest");
  for(const [i,n]of Object.entries({0:"base",1:"second",2:"outer",9:"bl7",22:"cl7",23:"el7",24:"eb7",25:"modes",28:"f6Modes"}))eq("older supply slot "+i,supply.older_destructure[Number(i)],n);
  eq("same public ordered arguments",pub[1].args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  eq("same public input map",pub[1].args,supply.public_arguments);
  check("whole parent first",pub[1].type.startsWith("(EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧\n      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧"));
  check("one literal parent call",pub[1].body.includes("seventeen_older_short_exit L W P J a r u v q h p g b c e f old"));
  check("guarded appended consequence",pub[1].type.includes("(q 6 = 17 → a 6 = 6 →"));
  check("no Actual endpoint or new predecessor",!/\b(previous_columns|retain_same_actual|orbit|Canonical)\b/.test(R.maskLeanPreservingLength(src)));
  for(const literal of [
    "have aa := system.2.2.2.1",
    "have roomL : 9 < L := by",
    "have widthNine : L = 9 := by omega",
    "have center := aa.2.2.2.2 4 (by omega) (by omega)",
    "rw [a4] at center",
    "have roomJ : 8 < J := by omega",
    "have fc8 := actual_growing_cell J f 8 af endF (by omega) roomJ"
  ])check("center/room literal "+literal,bound.body.includes(literal));
  const centerPos=bound.body.indexOf("have center :="),roomPos=bound.body.indexOf("have roomJ :"),cellPos=bound.body.indexOf("have fc8 :=");
  check("center strictly before F room and cell8",centerPos>=0&&centerPos<roomPos&&roomPos<cellPos);
  const centerRequest=api.primitive_requests.find(p=>p.name==="Admissible");
  check("complete true center clause",centerRequest.audit.type.includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  eq("Foundation center owner",centerRequest.source.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  for(const literal of [
    "GCell (a 7) (a 6) (r 7) (carry a 7) (carry a (L - 6))",
    "GCell (q 7) (q 6) (h 7) (carry q 7) (carry q (W - 6))",
    "GCell (q 8) (q 7) (h 8) (carry q 8) (carry q (W - 7))",
    "GCell (a 8) (a 7) (r 8) (carry a 8) (carry a (L - 7))",
    "GCell (f 7) (f 6) (e 7) (carry f 7) (carry f (J - 6))",
    "GCell (f 8) (f 7) (e 8) (carry f 8) (carry f (J - 7))",
    "coupled_nine_step P h p g 6 keptHP (by omega) nine6.1",
    "coupled_nine_step P h p g 7 keptHP (by omega) band7",
    "have g8 : g 8 = 9 := band.1.1",
    "firstExit.2.2 k positive exited before",
    "before 4 (by omega)","before 5 (by omega)",
    "growing_nine_at W P q h p g 7 keptCtx",
    "growing_low_exit W P q h p g 7 keptCtx",
    "growing_low_exit W P q h p g 8 keptCtx"
  ])check("same physical span "+literal,src.includes(literal));
  check("older upper bound explicit",bound.type.endsWith("e 8 ≤ 12"));
  eq("upper scalar conclusion",E.apiDecl(src,"two_eleven_growing_upper").type,"y ≤ 12");
  eq("lower scalar conclusion",E.apiDecl(src,"continued_eighth_requires_high_e").type,"15 ≤ e");
  check("continuation only within q15 branch",main.body.indexOf("have low8 : CoupledLowExit")>main.body.indexOf("fourteen_seventh_nine"));
  check("same existing first-exit bound",main.body.includes("have lower : 4 ≤ k"));
  check("four Q7 alternatives",["q 7 = 15","q 7 = 16","q 7 = 17","q 7 = 18"].every(x=>pub[0].body.includes(x)));
  check("universal supplied first-exit clauses",pub[0].body.includes("∀ k, 1 ≤ k →")&&pub[0].body.includes("GrowingCoupledLowExit W P q h p g (3 + k)")&&pub[0].body.includes("∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)"));
  const peer=JSON.parse(I.PARENT_PEER),receipt=JSON.parse(I.PARENT_PEER_RECEIPT);
  eq("parent peer exact source",peer.selected.source,H.ident(I.PARENT_SOURCE));
  eq("parent peer exact full audit",peer.selected.full,H.ident(I.PARENT_FULL));
  eq("parent peer receipt binding",receipt.decision,H.ident(I.PARENT_PEER));
  eq("parent peer source-only status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("manual topic count",JSON.parse(I.TOPICS).count,26);
  for(const [k,v]of Object.entries(api.execution))eq("execution zero "+k,v,0);
  return {schema:"p196.392.u17-six-short-exit.checks.v1",status:"DATA_AND_SOURCE_TEXT_ONLY",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
