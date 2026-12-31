function checkU17ShortExit(H,E,R,X,F,I,M) {
  const checks=[];
  const check=(name,pass,details=null)=>checks.push({name,pass:Boolean(pass),details});
  const compact=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>600?{representation:typeof v==="string"?"UTF8_TEXT":"CANONICAL_JSON",identity:H.ident(s),...(Array.isArray(v)?{items:v.length}:{})}:v;};
  const eq=(name,actual,expected)=>check(name,JSON.stringify(actual)===JSON.stringify(expected),{actual:compact(actual),expected:compact(expected)});
  const ident=s=>H.ident(s);
  for(const [key,pin] of Object.entries(M.inputs)) eq("input identity "+key,ident(I[key]),pin.identity);
  const src=I.SOURCE,api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
  const sourceDecls=[...src.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>E.apiDecl(src,m[1]));
  const publicDecls=sourceDecls.filter(d=>!d.declaration.startsWith("private "));
  const privateDecls=sourceDecls.filter(d=>d.declaration.startsWith("private "));
  eq("source public names",publicDecls.map(d=>d.name),["SeventeenEightExitData","seventeen_older_short_exit"]);
  eq("source imports",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts"]);
  eq("source options",[...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
  check("no unproved declaration or native tactic",!/\b(sorry|admit|axiom|native_decide)\b/.test(R.maskLeanPreservingLength(src)));
  eq("public API inventory",api.public.length,2);eq("private API inventory",api.private.length,15);
  for(const d of publicDecls) {
    const a=api.public.find(x=>x.name===d.name);
    check("public API present "+d.name,!!a);
    for(const k of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])
      eq("public "+d.name+" "+k,a[k],d[k]);
  }
  for(const d of privateDecls) {
    const a=api.private.find(x=>x.name===d.name);
    check("private API present "+d.name,!!a);
    for(const k of ["header","type","args","arity","body","declaration"])
      eq("private "+d.name+" "+k,a[k],d[k]);
  }
  const pb=X(I.PUBLIC),ib=X(I.IMPORTED),fb=X(I.FULL),oldb=X(I.PARENT_FULL);
  eq("public examples",pb,publicDecls.map(E.publicExample));
  const step=E.apiDecl(I.COUPLED,"coupled_nine_step");
  eq("new imported complete request",ib,[E.publicExample(step)]);
  const query=b=>[...b.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  eq("public queries",query(I.PUBLIC),publicDecls.map(d=>d.qualified));
  eq("imported delta query",query(I.IMPORTED),[step.qualified]);
  check("public own namespace open",I.PUBLIC.includes("open Direct196Nongrowth.TwoEntryTenSeventeenShortExit\n"));
  check("public parent namespace open",I.PUBLIC.includes("open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts\n"));
  eq("full ordered query inventory",query(I.FULL),api.full_query_inventory);
  eq("full query uniqueness",new Set(query(I.FULL)).size,286);
  eq("full query order",query(I.FULL),[...query(I.PARENT_FULL),...query(I.IMPORTED),...query(I.PUBLIC)]);
  eq("whole parent examples preserved",fb.slice(0,oldb.length),oldb);
  eq("new full suffix examples",fb.slice(oldb.length),[...ib,...pb]);
  const inventory=b=>{
    const blocks=X(b);let argumentsCount=0;
    for(const [i,x] of blocks.entries()) {
      const d=E.apiDecl("namespace Count\n"+x.replace(/^example/,"theorem audit_"+i)+"\nend Count","audit_"+i);
      argumentsCount+=d.arity;
    }
    return {queries:query(b).length,arguments:argumentsCount,bodies:blocks.filter(x=>/\brfl\b/.test(x)||x.slice(x.lastIndexOf(":= by")+5).trim().startsWith("constructor")).length};
  };
  eq("public full inventory",inventory(I.PUBLIC),api.counts.public);
  eq("imported delta inventory",inventory(I.IMPORTED),api.counts.imported_delta);
  eq("parent full inventory",inventory(I.PARENT_FULL),api.counts.parent);
  eq("new full inventory",inventory(I.FULL),api.counts.full);
  for(const u of api.used_public) {
    const owner=I[u.owner_key],d=E.apiDecl(owner,u.name);
    eq("used owner identity "+u.name,ident(owner),u.source);
    for(const k of ["qualified","namespace","header","binders","type","args","arity","body","declaration"])
      eq("used literal "+u.name+" "+k,u[k],d[k]);
    check("used complete query "+u.name,query(I.FULL).includes(d.qualified));
  }
  const ownerBySha=Object.fromEntries(["CORE","OUTER","ENTRY","COUPLED","GROWING","UNIFORM"].map(k=>[ident(I[k]).git_blob,I[k]]));
  for(const c of inv.copied_private) {
    const donor=E.decl(ownerBySha[c.owner],c.name);
    eq("private donor "+c.name,c.original,donor);
    let forward=c.original;
    for(const e of [...c.guarded_sequence_edits].reverse()) {
      eq("private edit before "+c.name+" "+e.order,forward.slice(e.offset,e.offset+e.before.length),e.before);
      forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);
    }
    eq("private copied successor "+c.name,forward,E.decl(src,c.name));
    eq("private selected metadata "+c.name,forward,c.selected||c.original);
    let reverse=forward;
    let shift=0;
    const located=c.guarded_sequence_edits.map(e=>{const z={...e,after_offset:e.offset+shift};shift+=e.after.length-e.before.length;return z;});
    for(const e of located.reverse()) {
      eq("private edit inverse before "+c.name+" "+e.order,reverse.slice(e.after_offset,e.after_offset+e.after.length),e.after);
      reverse=reverse.slice(0,e.after_offset)+e.before+reverse.slice(e.after_offset+e.after.length);
    }
    eq("private copied inverse "+c.name,reverse,c.original);
  }
  eq("source creation before",inv.source_creation.before,"");
  eq("source creation after",inv.source_creation.after,src);
  eq("source creation identity",inv.source_creation.after_identity,ident(src));
  for(const [i,key]of ["PUBLIC","IMPORTED"].entries()){
    eq("audit creation before "+key,inv.audit_creations[i].before,"");
    eq("audit creation after "+key,inv.audit_creations[i].after,I[key]);
    eq("audit creation identity "+key,inv.audit_creations[i].after_identity,ident(I[key]));
  }
  eq("whole full audit forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
  check("full inverse prefix present",I.FULL.startsWith(inv.full_audit.prefix));
  check("full inverse suffix present",I.FULL.endsWith(inv.full_audit.suffix));
  const recovered=I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length);
  eq("whole full audit inverse",recovered,I.PARENT_FULL);
  eq("inverse parent audit identity",inv.full_audit.before_identity,ident(I.PARENT_FULL));
  eq("inverse new audit identity",inv.full_audit.after_identity,ident(I.FULL));
  const carry=E.apiDecl(I.CORE,"EightSeventeenCarryData"),older=E.apiDecl(I.OUTER,"EightSeventeenOlderData");
  const fields=d=>F.rightSpineFields(d.body,R.maskLeanPreservingLength);
  eq("complete parent fields",fields(older),supply.complete_parent_fields);
  eq("complete carry fields",fields(carry),supply.carry_fields);
  eq("new data fields",fields(publicDecls[0]),supply.new_fields);
  eq("parent field count",fields(older).length,33);
  eq("carry field count",fields(carry).length,37);
  eq("new field count",fields(publicDecls[0]).length,15);
  const privateProof=E.apiDecl(src,"eight_exit_from_carry");
  eq("carry destructure",F.proofTupleNames(privateProof.body,"rcases old with"),supply.carry_destructure);
  eq("carry destructure size",supply.carry_destructure.length,37);
  const selectedNames={0:"system",3:"firstExit",4:"u17",22:"h5",23:"p5",24:"g5",27:"_nine5",28:"nine6",29:"h6",30:"p6",31:"g6",36:"modes"};
  for(const [i,n]of Object.entries(selectedNames))eq("carry binding "+i,supply.carry_destructure[Number(i)],n);
  const theorem=publicDecls[1];
  eq("public ordered arguments",theorem.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  eq("public same parent first",theorem.type,"EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧\n      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)");
  check("public uses same carry",theorem.body.includes("a r u v q h p g b old.1.1 eight"));
  check("public no new original endpoint call",!/\b(canonical|previous_columns|retain_same_actual|orbit)\b/.test(theorem.body));
  for(const literal of [
    "GCell (a 7) (a 6) (r 7) (carry a 7) (carry a (L - 6))",
    "GCell (q 7) (q 6) (h 7) (carry q 7) (carry q (W - 6))",
    "GCell (q 8) (q 7) (h 8) (carry q 8) (carry q (W - 7))",
    "coupled_nine_step P h p g 6 keptHP (by omega) nine6.1",
    "coupled_nine_step P h p g 7 keptHP (by omega) band7",
    "actual_back P h 8 ah",
    "firstExit.2.2 k positive exited before",
    "before 4 (by omega)",
    "before 5 (by omega)",
    "growing_low_exit W P q h p g 7 keptCtx",
    "growing_nine_at W P q h p g 7 keptCtx",
    "growing_low_exit W P q h p g 8 keptCtx"
  ])check("physical source span "+literal,src.includes(literal));
  check("supplied offset bound present",privateProof.body.includes("have lower : 4 ≤ k"));
  check("both Q7 alternatives retained",publicDecls[0].body.includes("(q 7 = 17 ∧ k = 4) ∨ (q 7 = 18 ∧ k = 5)"));
  for(const p of api.primitive_requests)check("inherited primitive query "+p.qualified,query(I.FULL).includes(p.qualified));
  const peer=JSON.parse(I.PARENT_PEER),receipt=JSON.parse(I.PARENT_PEER_RECEIPT);
  eq("parent peer selected core",peer.selected.core,ident(I.CORE));
  eq("parent peer selected outer",peer.selected.outer,ident(I.OUTER));
  eq("parent peer full audit",peer.selected.full,ident(I.PARENT_FULL));
  eq("parent peer receipt decision",receipt.decision,ident(I.PARENT_PEER));
  eq("parent peer source-only status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("manual topic count",JSON.parse(I.TOPICS).count,22);
  const execution=api.execution;
  for(const [k,v]of Object.entries(execution))eq("unentered execution "+k,v,0);
  return {schema:"p196.392.u17-short-exit.checks.v1",status:"DATA_AND_SOURCE_TEXT_ONLY",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}