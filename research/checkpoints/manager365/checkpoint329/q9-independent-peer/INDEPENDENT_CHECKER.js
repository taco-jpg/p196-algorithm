function checkQ9Independent(H,S,P,B,M) {
  const checks=[];
  const add=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b),
    JSON.stringify(a)===JSON.stringify(b)?undefined:{actual:a,expected:b});
  const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
  const norm=s=>P.mask(clean(s)).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
  const api=JSON.parse(B.API),inv=JSON.parse(B.INVERSE),packet=JSON.parse(B.AUTHOR_COMPLETE),
    receipt=JSON.parse(B.AUTHOR_RECEIPT),authorManifest=JSON.parse(B.AUTHOR_INPUTS);
  const scan={};
  for(const key of ["SOURCE","PARENT","DIRECT_TRANSPORT","OLDER_PHASE","CORE","OUTER","ENTRY","GROWING","COUPLED","UNIFORM"]) scan[key]=S.scan(B[key]);
  const decl=(key,name)=>scan[key].find(d=>d.name===name);
  const pub=P.blocks(B.PUBLIC),full=P.blocks(B.FULL),parent=P.blocks(B.PARENT_FULL);
  const queries=t=>[...t.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]);
  const bodyCount=bs=>bs.filter(b=>/\brfl\b/.test(b.proof)||b.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length;
  const imports=t=>[...P.mask(t).matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim());
  for(const [key,record] of Object.entries(M.inputs)) eq("input identity: "+key,H.ident(B[key]),record.identity);
  eq("author complete receipt",H.ident(B.AUTHOR_COMPLETE),receipt.complete);
  eq("author members",packet.members.length,14);
  eq("receipt members",receipt.member_count,14);
  for(const member of packet.members){
    eq("whole author member: "+member.path,H.ident(member.body),member.identity);
    const key=Object.keys(M.inputs).find(k=>M.inputs[k].identity.git_blob===member.identity.git_blob);
    add("referenced body available: "+member.path,!!key);
    if(key)eq("member/read body equality: "+member.path,member.body,B[key]);
  }
  for(const [key,record] of Object.entries(authorManifest.inputs))eq("author input join: "+key,H.ident(B[key]),record.identity);
  eq("API source selection",H.ident(B.SOURCE),api.selected.source);
  eq("API public selection",H.ident(B.PUBLIC),api.selected.public);
  eq("API full selection",H.ident(B.FULL),api.selected.full);
  eq("sole source import",imports(B.SOURCE),["P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"]);
  eq("source import pin",H.ident(B.PARENT),api.direct_imports[0].source);
  eq("source declaration count",scan.SOURCE.length,16);
  eq("source public/private count",[scan.SOURCE.filter(d=>!d.private).length,scan.SOURCE.filter(d=>d.private).length],[7,9]);
  eq("public API ordered names",scan.SOURCE.filter(d=>!d.private).map(d=>d.name),api.public.map(d=>d.name));
  eq("private API ordered names",scan.SOURCE.filter(d=>d.private).map(d=>d.name),api.private.map(d=>d.name));
  for(const d of [...api.public,...api.private]){
    const x=decl("SOURCE",d.name);
    add("declaration found: "+d.name,!!x);
    if(!x)continue;
    eq("header literal: "+d.name,x.header,d.header);
    eq("ordered binders: "+d.name,x.binders,d.binders);
    eq("ordered arguments: "+d.name,x.args,d.args);
    eq("arity: "+d.name,x.arity,d.arity);
    eq("complete type: "+d.name,x.type,d.type);
    eq("complete body: "+d.name,clean(x.body),clean(d.body));
    eq("complete declaration: "+d.name,clean(x.declaration),clean(d.declaration));
    eq("source offset: "+d.name,x.offset,d.offset);
  }
  for(const d of api.used_public){
    const x=decl(d.input,d.name);
    add("used owner declaration exists: "+d.name,!!x);
    eq("used owner identity: "+d.name,H.ident(B[d.input]),d.source_identity);
    if(!x)continue;
    eq("used header: "+d.name,x.header,d.header);
    eq("used type: "+d.name,x.type,d.type);
    eq("used arguments: "+d.name,x.args,d.args);
    eq("used definition/proof body: "+d.name,clean(x.body),clean(d.body));
    eq("used full declaration: "+d.name,clean(x.declaration),clean(d.declaration));
    const matches=parent.filter(b=>b.query===d.qualified);
    eq("used full audit assertion count: "+d.name,matches.length,1);
    if(matches.length===1){
      eq("used assertion arguments: "+d.name,matches[0].args,x.args);
      if(x.kind==="def")eq("used full predicate assertion: "+d.name,norm(matches[0].type),norm(d.qualified+" "+x.args.join(" ")+" ↔ ("+clean(x.body)+")"));
      else eq("used theorem assertion type: "+d.name,norm(matches[0].type),norm(x.type));
    }
  }
  for(const c of api.copied_private){
    const now=decl("SOURCE",c.name),old=decl("PARENT",c.name);
    eq("copied private donor identity: "+c.name,H.ident(B.PARENT),c.owner);
    eq("copied private donor literal: "+c.name,clean(old.declaration),c.declaration);
    eq("copied private target literal: "+c.name,clean(now.declaration),c.declaration);
  }
  eq("public inventory",[pub.length,pub.reduce((a,b)=>a+b.args.length,0),bodyCount(pub)],[7,86,4]);
  eq("parent inventory",[parent.length,parent.reduce((a,b)=>a+b.args.length,0),bodyCount(parent)],[301,2484,167]);
  eq("full inventory",[full.length,full.reduce((a,b)=>a+b.args.length,0),bodyCount(full)],[308,2570,171]);
  eq("full distinct query count",new Set(full.map(b=>b.query)).size,308);
  eq("full query inventory",queries(B.FULL),api.full_query_inventory);
  eq("source public query inventory",queries(B.SOURCE),api.public.map(d=>d.name));
  eq("public qualified queries",queries(B.PUBLIC),api.public.map(d=>d.qualified));
  for(let i=0;i<parent.length;i++){
    eq("retained parent whole assertion "+(i+1),full[i].block,parent[i].block);
    eq("retained parent axiom query "+(i+1),full[i].query,parent[i].query);
  }
  for(let i=0;i<pub.length;i++){
    const d=api.public[i],p=pub[i],f=full[parent.length+i];
    eq("new public/query "+d.name,p.query,d.qualified);
    eq("new full/public block "+d.name,f.block,p.block);
    eq("new full/public query "+d.name,f.query,p.query);
    eq("new public binders "+d.name,norm(p.binders),norm(d.binders));
    eq("new ordered applied arguments "+d.name,p.args,d.args);
    const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
    eq("new complete assertion type "+d.name,norm(p.type),norm(expected));
    eq("new assertion proof "+d.name,norm(p.proof),norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
    for(const [label,b] of [["public",p],["full",f]]){
      add(label+" own namespace before assertion "+d.name,b.opens.includes(d.namespace));
      for(const line of d.opens){
        for(const ns of line.replace(/^open /,"").trim().split(/\s+/))add(label+" provider namespace before "+d.name+" / "+ns,b.opens.includes(ns));
      }
    }
  }
  for(const r of api.primitive_requests){
    const b=parent.find(b=>b.query===r.qualified);
    add("primitive query available "+r.name,!!b);
    if(b){
      eq("primitive full type "+r.name,norm(b.type),norm(r.audit.type));
      eq("primitive full proof "+r.name,norm(b.proof),norm(r.audit.proof));
      eq("primitive arguments "+r.name,b.args,r.audit.args);
    }
    eq("primitive Foundation identity "+r.name,H.ident(B.FOUNDATION),r.source);
  }
  add("carry declared owner used consistently",!/\bFoldedDecimal\.carry\b/.test(P.mask(B.FULL))&&
    parent.some(b=>b.query==="DecimalDigits.carry"&&b.type.includes("DecimalDigits.carry q i")));
  add("carry original defining recursion",B.FOUNDATION.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
  for(const b of parent.filter(b=>/\blet\b/.test(b.type))){
    eq("inherited full let assertion unchanged "+b.query,full.find(f=>f.query===b.query).block,b.block);
  }
  eq("source creation identity",H.ident(inv.source_creation.added_body),inv.source_creation.after_identity);
  eq("source creation literal",inv.source_creation.added_body,B.SOURCE);
  eq("source inverse empty identity",H.ident(B.SOURCE.slice(inv.source_creation.added_body.length)),inv.source_creation.before_identity);
  eq("public creation literal",inv.public_audit_creation.added_body,B.PUBLIC);
  eq("public inverse empty identity",H.ident(B.PUBLIC.slice(inv.public_audit_creation.added_body.length)),inv.public_audit_creation.before_identity);
  eq("full forward exact",inv.full_audit.prefix+B.PARENT_FULL+inv.full_audit.suffix,B.FULL);
  eq("full reverse exact",B.FULL.slice(inv.full_audit.prefix.length,B.FULL.length-inv.full_audit.suffix.length),B.PARENT_FULL);
  eq("full inverse parent identity",H.ident(B.PARENT_FULL),inv.full_audit.before_identity);
  eq("full inverse selected identity",H.ident(B.FULL),inv.full_audit.after_identity);
  eq("generic original binders retained",decl("SOURCE","ten_phase_to_existing_exit_with_nine").binders,decl("PARENT","ten_phase_to_existing_exit").binders);
  eq("original17 endpoint binders retained",decl("SOURCE","seventeen_fifteen_nine_departure").binders,decl("PARENT","seventeen_fifteen_variable_transport").binders);
  eq("original17 endpoint arguments",decl("SOURCE","seventeen_fifteen_nine_departure").args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  eq("generic parent complete first type",norm(decl("SOURCE","ten_phase_to_existing_exit_with_nine").type),
    norm("("+decl("PARENT","ten_phase_to_existing_exit").type+") ∧ NineDepartureRestriction W P q h p g u v i j"));
  eq("endpoint parent complete first type",norm(decl("SOURCE","seventeen_fifteen_nine_departure").type),
    norm("("+decl("PARENT","seventeen_fifteen_variable_transport").type+") ∧ (q 6 = 17 → a 6 = 15 → SeventeenFifteenNinePhaseData W P q h p g u v)"));
  eq("raw complete existing-exit type",norm(decl("SOURCE","ten_phase_nine_departure_to_existing_exit").type),
    norm("TenPhaseExitData W P q h p g u v i j ∧ NineDepartureRestriction W P q h p g u v i j"));
  const endpoint=decl("SOURCE","seventeen_fifteen_nine_departure").body,
    generic=decl("SOURCE","ten_phase_to_existing_exit_with_nine").body,
    raw=decl("SOURCE","ten_phase_nine_departure_to_existing_exit").body,
    middle=decl("SOURCE","middle_nine_departure").body,
    following=decl("SOURCE","nine_departure_following").body;
  eq("one exact parent endpoint call",(endpoint.match(/\bseventeen_fifteen_variable_transport\b/g)||[]).length,1);
  eq("one exact generic parent call",(generic.match(/\bten_phase_to_existing_exit\b/g)||[]).length,1);
  for(const [label,body,snippets] of [
    ["endpoint",endpoint,["have supplied := retained.2 seventeen fifteen k hk exited before ten","have system := old.1.1.1","system.2.2.1","have bound := supplied.1","ctx room supplied.2","exact ⟨supplied, refined.2⟩"]],
    ["raw",raw,["rcases data with ⟨exited, before, _selected⟩","walk (count - 1) (by omega)","i + 2 * (count - 1) + 1 = s - 1","have small : g j ≤ 4 := exited.1.1.1","before (s + 1)","selected.1.1.1"]],
    ["middle",middle,["carry q (W - (s - 1))","actual_growing_cell W q s","nine_band_step P g (s - 1) ag gend guard","growing_nine_at W P q h p g s"]],
    ["following",following,["s + 1 - 1 = s","actual_growing_cell W q (s + 1)","previous, q9, ql0, qb0","nine_band_step P g s ag gend guard","growing_low_exit W P q h p g (s + 1)","s + 1 + 1 = s + 2"]]
  ])for(const snippet of snippets)add("same-object proof link "+label+" / "+snippet,body.includes(snippet));
  add("room derived before following map",raw.indexOf("have interior : s < j")<raw.indexOf("have following := nine_departure_following"));
  add("same original before used after following map",raw.indexOf("have following := nine_departure_following")<raw.indexOf("before (s + 1)"));
  const restriction=decl("SOURCE","NineDepartureRestriction").body;
  eq("quantified restriction intact",norm(restriction),norm("∀ count, 0 < count → i + 2 * count ≤ j → TenPhaseWalk W P q h p g u v i count → q (i + 2 * count) = 9 → j = i + 2 * count + 1 ∧ NineDepartureExitData W P q h p g (i + 2 * count)"));
  const phaseData=decl("SOURCE","SeventeenFifteenNinePhaseData").body;
  eq("quantified endpoint predicate intact",norm(phaseData),norm("∀ k, 6 ≤ k → GrowingCoupledLowExit W P q h p g (3 + k) → (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) → q 7 = 10 → (3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧ NineDepartureRestriction W P q h p g u v 7 (3 + k)"));
  add("retained older-to-system projection",decl("OUTER","EightSeventeenOlderData").body.startsWith("(EightSeventeenCarryData")&&decl("CORE","EightSeventeenCarryData").body.startsWith("EightEntrySystem"));
  add("retained system-to-context projection",norm(decl("ENTRY","EightEntrySystem").body).startsWith(norm("8 < L ∧ W = L + 1 ∧ SameGrowingCoupledContext W P q h p g")));
  add("context retains whole SourceGuard",decl("COUPLED","SameCoupledContext").body.includes("Direct196History100.SourceGuard g P"));
  eq("parent peer exact pin",H.ident(B.PARENT_PEER),api.direct_imports[0].peer.decision);
  eq("parent peer receipt exact pin",H.ident(B.PARENT_PEER_RECEIPT),api.direct_imports[0].peer.receipt);
  for(const token of ["by_contra","Nat.find","sorry","admit","native_decide","axiom"]){
    add("new source absent token "+token,!(new RegExp("\\b"+token.replace(".","\\.")+"\\b")).test(P.mask(B.SOURCE).replace(/^#print axioms .*/gm,"")));
  }
  add("new source exact options",B.SOURCE.includes("set_option autoImplicit false\nset_option Elab.async false"));
  add("new source no Actual wrapper",!/^theorem (?:actual_|original)/m.test(P.mask(B.SOURCE)));
  eq("author reproduced report identity",M.author_reproduction.report,H.ident(B.AUTHOR_CHECKS));
  const author=JSON.parse(B.AUTHOR_CHECKS);
  eq("author completed counts",[author.total,author.passed,Array.isArray(author.failed)?author.failed.length:author.failed],[1057,1057,0]);
  return {schema:"p196.295.q9-independent-checks.v1",scope:"SOURCE_DATA_ONLY_NOT_LEAN_EXECUTION",
    total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks};
}
