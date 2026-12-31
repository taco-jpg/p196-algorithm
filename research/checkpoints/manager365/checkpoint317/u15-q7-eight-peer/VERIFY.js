
return function verify(I,H,P){
 const checks=[];const ok=(name,value)=>{checks.push({name,pass:!!value});};
 const eq=(name,a,b)=>ok(name,JSON.stringify(a)===JSON.stringify(b));
 const norm=s=>s.replace(/\s+/g," ").trim();
 const parse=b=>{const a=P.topAssign(b),head=b.slice(0,a).replace(/^example\b/,"").trim(),c=P.topColon(head);return {binders:head.slice(0,c).trim(),type:head.slice(c+1).trim(),args:P.binderArgs(head.slice(0,c).trim()),proof:b.slice(a+2).trim().replace(/^by\s*/,"")};};
 const topAnd=s=>{const out=[];let depth=0,start=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="∧"&&depth===0){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;};
 for(const [sha,body] of Object.entries(I.raws))eq("whole body "+sha,H.ident(body).git_blob,sha);
 const source=I.raws[I.source],pub=I.raws[I.public],full=I.raws[I.full],parent=I.raws[I.parentFull];
 const api=JSON.parse(I.raws[I.api]),inverse=JSON.parse(I.raws[I.inverse]);
 const complete=JSON.parse(I.raws[I.complete]);
 const records=complete.records;
 eq("author complete has thirteen records",records.length,13);
 for(const r of records){const id=r.identity??{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};eq("author member "+r.path,H.ident(r.body),id);}
 eq("selected source",api.selected_source,H.ident(source));
 eq("full inventory",api.inventory.full,{queries:237,args:1836,bodies:130});
 eq("public inventory",api.inventory.public,{queries:2,args:23,bodies:1});
 eq("public names",api.public.map(d=>d.name),["EightEightUpstreamData","eight_eight_upstream"]);
 const declarations=api.public.map(d=>P.apiDecl(source,d.name,H.ident(source)));
 for(let i=0;i<declarations.length;i++){const a=api.public[i],d=declarations[i];for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])eq("public "+d.name+" "+k,d[k],a[k]);}
 const pubBlocks=P.assertionBlocks(pub),fullBlocks=P.assertionBlocks(full),parentBlocks=P.assertionBlocks(parent);
 eq("public queries",pubBlocks.length,2);eq("full queries",fullBlocks.length,237);eq("parent queries",parentBlocks.length,235);
 eq("public explicit arguments",pubBlocks.map(parse).reduce((n,d)=>n+d.args.length,0),23);
 eq("full explicit arguments",fullBlocks.map(parse).reduce((n,d)=>n+d.args.length,0),1836);
 for(let i=0;i<2;i++){eq("public assertion "+i,pubBlocks[i],P.publicExample(declarations[i]));eq("appended assertion "+i,fullBlocks[235+i],pubBlocks[i]);}
 for(let i=0;i<235;i++)eq("unchanged inherited assertion "+i,fullBlocks[i],parentBlocks[i]);
 eq("full print query count",[...full.matchAll(/^#print axioms /gm)].length,237);
 eq("public print names",[...pub.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),api.public.map(d=>d.qualified));
 eq("source addition literal",inverse.source_addition.body,source);
 eq("public addition literal",inverse.public_audit_addition.body,pub);
 const f=inverse.full_audit_transformation;
 eq("audit forward reconstruction",f.prefix+parent+f.suffix,full);
 eq("audit inverse reconstruction",full.slice(f.prefix.length,full.length-f.suffix.length),parent);
 eq("forward parent identity",f.parent,H.ident(parent));eq("forward selected identity",f.selected,H.ident(full));
 for(const d of api.private_equation_helpers){
  const actual=P.apiDecl(source,d.name,H.ident(source)),owner=P.apiDecl(I.raws[I.helperOwner],d.name,H.ident(I.raws[I.helperOwner]));
  for(const k of ["header","binders","type","args","arity","body","declaration"])eq("private helper "+d.name+" "+k,actual[k],d[k]);
  eq("literal existing helper "+d.name,actual.declaration,owner.declaration);
 }

 for(const x of api.used_imported_contracts){
  const got=parse(parentBlocks[x.index]),a=x.assertion;
  eq("inherited used args "+x.qualified,got.args,a.args);
  eq("inherited used binders "+x.qualified,norm(got.binders),norm(a.binders));
  eq("inherited used type "+x.qualified,norm(got.type),norm(a.type));
  eq("inherited used proof "+x.qualified,norm(got.proof),norm(a.proof));
  if(x.owner_source&&I.raws[x.owner_source]&&x.qualified!=="DecimalDigits.carry"){
   const name=x.qualified.split(".").at(-1),d=P.apiDecl(I.raws[x.owner_source],name,H.ident(I.raws[x.owner_source]));
   eq("defining owner query "+name,d.qualified,x.qualified);
   eq("defining owner full assertion "+name,norm(P.publicExample(d)),norm(parentBlocks[x.index]));
  }
 }
 const foundation=I.raws[I.foundation],carry=P.apiDecl(foundation,"carry",H.ident(foundation));
 eq("actual recursive carry declaration",carry.declaration,"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
 const system=P.apiDecl(I.raws[I.systemOwner],"EightEntrySystem",H.ident(I.raws[I.systemOwner]));
 const ports=P.apiDecl(I.raws[I.helperOwner],"EightFifteenEightPorts",H.ident(I.raws[I.helperOwner]));
 const low=P.apiDecl(I.raws[I.parentSource],"EightLowReturnData",H.ident(I.raws[I.parentSource]));
 const systemFields=topAnd(system.body),portFields=topAnd(ports.body),lowFields=topAnd(low.body);
 eq("system field count",systemFields.length,16);
 eq("room from existing record",systemFields[0],"8 < L");
 eq("upstream width from existing record",systemFields[1],"W = L + 1");
 eq("low return projection keeps zero pair",norm(lowFields[0]),norm("((q 7 = 8 ∨ (q 7 = 7 ∧ g 7 = 0)) → ZeroBackLowExit W P q h p g 7 ∧ LowExitFollowingNine W P q h p g 7)"));
 ok("same return projection",lowFields[2].includes("RetainedPostReturn W P q h p g 7 returnIndex")&&lowFields[2].includes("9 ≤ returnIndex"));
 const match=/rcases ports with\s*⟨([\s\S]*?)⟩/.exec(source);
 const portNames=match[1].split(",").map(s=>s.trim());
 eq("ports destructuring arity",portNames.length,portFields.length);
 const usedPorts={rl8:"carry r 8 = 1",ul8:"carry u 8 = 0",vl7:"carry v 7 = 0",vb7:"carry v (W - 7) = 1",eqRU:"u 7 + 20 = 2 * r 7 + 1 + carry r (W - 8)",eqUV:"v 7 = 2 * u 7 + carry u (W - 8)"};
 for(const [n,v] of Object.entries(usedPorts))eq("true inlet or equation "+n,norm(portFields[portNames.indexOf(n)]),norm(v));
 const r13=portFields[portNames.indexOf("r13")];
 eq("retained r13 lookahead",norm(r13),norm("(r 7 = 13 → a 6 = 3 ∧ a 7 = 9 ∧ carry a 7 = 0 ∧ carry a (L - 6) = 0 ∧ carry a 8 = 0 ∧ carry a (L - 7) = 1 ∧ carry a (L - 8) = 1 ∧ carry r (W - 8) = 0 ∧ r 8 ≤ 9)"));
 const fields=topAnd(declarations[0].body);
 const expected=[
 "q 7 = 8","ZeroBackLowExit W P q h p g 7","LowExitFollowingNine W P q h p g 7",
 "r 7 = 13","u 7 = 7","v 7 = 14","carry r (W - 8) = 0","carry u (W - 8) = 0","carry v (W - 8) = 0","carry v 8 = 1",
 "a 6 = 3","a 7 = 9","carry a 7 = 0","carry a (L - 6) = 0","carry a 8 = 0","carry a (L - 7) = 1","carry a (L - 8) = 1",
 "q 8 = 10","a 8 = 10","r 8 = 0","u 8 = 2","v 8 = 4","carry a 9 = 1",
 "carry r 9 = 0","carry r (W - 9) = 1","carry u 9 = 0","carry u (W - 9) = 0","carry v 9 = 0","carry v (W - 9) = 1",
 "carry q 9 = 1","carry q (W - 8) = 1",
 "(∀ returnIndex, FirstGReturn P g 7 returnIndex → RetainedPostReturn W P q h p g 7 returnIndex ∧ 9 ≤ returnIndex)"];
 eq("new exact field count",fields.length,32);for(let i=0;i<32;i++)eq("new actual field "+i,norm(fields[i]),norm(expected[i]));
 eq("unchanged whole parent first",norm(declarations[1].type),norm("(EightEntrySystem L W P a r u v q h p g ∧ EightFifteenEightPorts L W P a r u v q h p g ∧ EightAllLowReturnData W P q h p g) ∧ (q 7 = 8 → EightEightUpstreamData L W P a r u v q h p g)"));
 eq("sole theorem caller inputs",declarations[1].args,["L","W","P","a","r","u","v","q","h","p","g","old"]);
 const code=P.scanLean(source);
 ok("no unfinished or unsafe proof command",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(code));
 eq("only four declarations",[...code.matchAll(/^(?:private )?(?:def|theorem)\s+(\S+)/gm)].map(m=>m[1]),["Cell","actual_ng_cell","EightEightUpstreamData","eight_eight_upstream"]);
 ok("whole prior record returned literally",code.includes("refine ⟨old, ?_⟩"));
 ok("same supplied return used",code.includes("have kept := returns.1.2.2.1 returnIndex first")&&code.includes("exact ⟨kept.1, kept.2.1 (Or.inl q78)⟩"));
 ok("no claimed occurrence or contradiction output",!/\bFalse\b/.test(declarations[1].type)&&!/\bExists\b|∃/.test(declarations[1].type));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.manager365.q7-eight.independent-source-checks.v1",status:failed.length?"FINDINGS":"PASS_SOURCE_API_ONLY_UNCOMPILED",total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,qualification:"Independent text, declaration, identity and inverse comparisons. Inherited235 assertions reused literally. Definition-body count129 inherited from closed parent plus1 new; no Lean parser, elaboration, replay, native axiom audit or proof enumeration ran."};
};
