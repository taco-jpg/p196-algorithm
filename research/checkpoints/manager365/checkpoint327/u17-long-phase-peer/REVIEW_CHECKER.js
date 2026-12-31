return function review(I){
 const H=Function(I.HASH.body)(),S=Function(I.SCANNER.body)(),P=Function(I.PARSER.body)();
 const F=Function(I.FIELDS.body+";return fields;")();
 const C=[],add=(name,pass,details)=>C.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b));
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const body=k=>I[k].body,parse=k=>JSON.parse(body(k));
 const ds=S.scan(body("SOURCE")),own=ds.filter(d=>!d.private),priv=ds.filter(d=>d.private);
 const decl=(k,n)=>S.scan(body(k)).find(d=>d.name===n);
 const blocks=k=>P.blocks(body(k)).map(b=>({...b,opens:[...new Set(b.opens)]}));
 const pub=blocks("PUBLIC"),full=blocks("FULL"),pf=blocks("PARENT_FULL");
 const api=parse("API"),inv=parse("INVERSE"),supply=parse("SUPPLY");
 for(const[k,v]of Object.entries(I))eq("whole input identity "+k,H.ident(v.body),v.identity);
 const packet=parse("COMPLETE"),receipt=parse("RECEIPT");
 eq("whole author carrier receipt",receipt.complete,I.COMPLETE.identity);
 eq("all16 author members",packet.members.length,16);
 eq("receipt member count",receipt.member_count,16);
 for(const m of packet.members){
  eq("carrier member rehash "+m.path,H.ident(m.body),m.identity);
  const r=receipt.members.find(x=>x.path===m.path);
  add("receipt member present "+m.path,!!r);
  if(r)eq("receipt member exact "+m.path,r.identity,m.identity);
 }
 const manifest=parse("AUTHOR_INPUTS");
 for(const[k,v]of Object.entries(manifest.inputs)){
  add("author input held "+k,!!I[k]);
  if(I[k])eq("author input expected identity "+k,I[k].identity,v.identity);
 }
 eq("selected source identity",packet.selected.source,I.SOURCE.identity);
 eq("selected public identity",packet.selected.public,I.PUBLIC.identity);
 eq("selected full identity",packet.selected.full,I.FULL.identity);
 eq("26 declarations",ds.length,26);
 eq("23 private declarations",priv.length,23);
 eq("three public declarations",own.map(x=>x.name),["FifteenNineContinuationData","SeventeenFifteenLongData","seventeen_fifteen_long_phase"]);
 eq("sole direct import",[...body("SOURCE").matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit"]);
 eq("unchanged safe options",[...body("SOURCE").matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]);
 add("no unproved/unchecked bypass",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|bv_decide)\b/.test(P.mask(body("SOURCE"))));
 add("no new actual wrapper or choice",!/\bCanonical\b|Classical\.choose|∃/.test(P.mask(body("SOURCE"))));
 for(const d of ds){
  const a=(d.private?api.private:api.public).find(x=>x.name===d.name);
  add("API declaration present "+d.name,!!a);
  if(!a)continue;
  for(const k of ["qualified","namespace","kind","header","binders","type","args","arity","body"])
   eq("independent parsed API "+d.name+" "+k,a[k],k==="body"?clean(d[k]):d[k]);
  eq("whole declaration "+d.name,a.declaration,clean(d.declaration));
  eq("exact declaration offset "+d.name,a.offset,d.offset);
 }
 const parentMain=decl("PARENT_SOURCE","seventeen_six_short_exit");
 const main=decl("SOURCE","seventeen_fifteen_long_phase");
 eq("same17 original ordered arguments",main.args,parentMain.args);
 eq("literal original17 binder header",main.binders,parentMain.binders);
 eq("exact full parent result first",norm(main.type),norm("("+parentMain.type+") ∧ (q 6 = 17 → a 6 = 15 → SeventeenFifteenLongData L W P a r u v q h p g)"));
 add("parent invoked exactly once",(main.body.match(/\bseventeen_six_short_exit\b/g)||[]).length===1);
 add("same ordered parent application",main.body.includes("seventeen_six_short_exit L W P J a r u v q h p g b c e f old"));
 add("no appended caller guard",main.args.length===17&&main.args.at(-1)==="old");
 add("guard enters only proof conclusion",main.body.includes("intro seventeen fifteen"));
 add("same old record passed to new proof",main.body.includes("fifteen_long_from_older L W P J a r u v q h p g b c e f old seventeen fifteen"));
 eq("public audit names",pub.map(b=>b.query),own.map(d=>d.qualified));
 for(let i=0;i<own.length;i++){
  const d=own[i],b=pub[i];
  eq("full public binders "+d.name,b.binders,d.binders);
  eq("all ordered public arguments "+d.name,b.args,d.args);
  const type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")":d.type;
  eq("complete public type/body "+d.name,norm(b.type),norm(type));
  eq("full public proof request "+d.name,norm(b.proof),d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
  add("own namespace before assertion "+d.name,b.opens.includes(d.namespace));
  add("parent namespace before assertion "+d.name,b.opens.includes("Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit"));
 }
 const inventory=bs=>[bs.length,bs.reduce((s,b)=>s+b.args.length,0),bs.filter(b=>/\brfl\b/.test(b.proof)||b.proof.trimStart().startsWith("constructor")).length];
 eq("public3/39/2",inventory(pub),[3,39,2]);
 eq("parent288/2303/159",inventory(pf),[288,2303,159]);
 eq("full291/2342/161",inventory(full),[291,2342,161]);
 eq("full query exact ordered extension",full.map(b=>b.query),[...pf.map(b=>b.query),...pub.map(b=>b.query)]);
 eq("API complete query inventory",full.map(b=>b.query),api.full_query_inventory);
 eq("291 distinct full queries",new Set(full.map(b=>b.query)).size,291);
 for(let i=0;i<pf.length;i++)eq("literal inherited full assertion "+i,full[i].block,pf[i].block);
 for(let i=0;i<pub.length;i++)eq("literal appended full assertion "+i,full[pf.length+i].block,pub[i].block);
 const firstExample=body("FULL").search(/^example\b/m);
 add("all imports precede all assertions",![...body("FULL").matchAll(/^import .+$/gm)].some(m=>m.index>firstExample));
 add("carry declared owner preserved",!/\bFoldedDecimal\.carry\b/.test(body("FULL"))&&full.some(b=>b.query==="DecimalDigits.carry"));
 for(const u of api.used_public){
  const d=decl(u.owner_key,u.name);
  add("literal owner declaration exists "+u.name,!!d);
  if(!d)continue;
  eq("owner identity "+u.name,I[u.owner_key].identity,u.source);
  for(const k of ["qualified","namespace","header","binders","type","args","arity"])
   eq("owner API "+u.name+" "+k,u[k],d[k]);
  eq("owner whole body "+u.name,clean(u.body),clean(d.body));
  eq("owner whole declaration "+u.name,clean(u.declaration),clean(d.declaration));
  eq("exact owner declaration source span "+u.name,body(u.owner_key).slice(u.offset,u.offset+u.declaration.length),u.declaration);
  const b=full.find(b=>b.query===d.qualified);
  add("owner full audit present "+u.name,!!b);
  if(b){
   eq("owner full binder order "+u.name,b.args,d.args);
   const t=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")":d.type;
   eq("owner full audited type "+u.name,norm(b.type).replace(/\s+\)/g,")"),norm(t).replace(/\s+\)/g,")"));
  }
 }
 for(const p of api.primitive_requests){
  const b=full.find(b=>b.query===p.qualified);
  add("primitive full request retained "+p.qualified,!!b);
  if(b){eq("primitive complete type "+p.qualified,b.type,p.audit.type);eq("primitive ordered arguments "+p.qualified,b.args,p.audit.args);eq("primitive literal proof "+p.qualified,b.proof,p.audit.proof);}
 }
 eq("source add-only preimage",inv.source_creation.before,"");
 eq("source exact construction",inv.source_creation.after,body("SOURCE"));
 eq("source creation identity",inv.source_creation.after_identity,I.SOURCE.identity);
 eq("all13 copied private declarations",inv.private_copies.length,13);
 for(const c of inv.private_copies){
  const donor=decl("PARENT_SOURCE",c.name),selected=decl("SOURCE",c.name);
  eq("copy owner pin "+c.name,c.owner,I.PARENT_SOURCE.identity.git_blob);
  eq("whole copied private donor "+c.name,c.declaration,clean(donor.declaration));
  eq("whole copied private selected "+c.name,c.declaration,clean(selected.declaration));
 }
 eq("public exact new construction",inv.public_audit_creation.after,body("PUBLIC"));
 eq("public empty preimage",inv.public_audit_creation.before,"");
 eq("full exact forward inverse",inv.full_audit.prefix+body("PARENT_FULL")+inv.full_audit.suffix,body("FULL"));
 eq("full exact backward inverse",body("FULL").slice(inv.full_audit.prefix.length,body("FULL").length-inv.full_audit.suffix.length),body("PARENT_FULL"));
 eq("old full identity",inv.full_audit.before_identity,I.PARENT_FULL.identity);
 eq("new full identity",inv.full_audit.after_identity,I.FULL.identity);
 const room=decl("SOURCE","older_room"),same=decl("SOURCE","nine_continuation_from_system"),long=decl("SOURCE","fifteen_long_from_older");
 const cont=decl("SOURCE","FifteenNineContinuationData"),data=decl("SOURCE","SeventeenFifteenLongData");
 add("room derives exact same System",room.body.includes("have system := old.1.1.1"));
 add("room uses same A admissibility",room.body.includes("have aa := system.2.2.2.1"));
 add("room uses existing8<L",room.body.includes("have room := system.1"));
 add("room contradiction at true center4",room.body.includes("have widthNine : L = 9 := by omega")&&room.body.includes("aa.2.2.2.2 4 (by omega) (by omega)")&&room.body.includes("rw [a4] at center"));
 add("room established before all A9 cells",long.body.indexOf("have roomL := older_room")<long.body.indexOf("rcases old.1.1")&&same.binders.includes("(roomL : 9 < L)")&&same.body.includes("actual_growing_cell L a 9 aa endA (by omega) roomL"));
 add("no added caller room",!main.binders.includes("room")&&!main.binders.includes("9 <"));
 add("same supplied k and before",long.body.includes("intro k long _exited before")&&data.body.includes("∀ k, 6 ≤ k →")&&data.body.includes("GrowingCoupledLowExit W P q h p g (3 + k)")&&data.body.includes("(∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n))"));
 add("complete band7 from before4",long.body.includes("simpa using before 4 (by omega)"));
 add("complete band8 from before5",long.body.includes("simpa using before 5 (by omega)"));
 add("full same System kept for continuation",long.body.includes("have keptSystem := system")&&long.body.includes("L W P a r u v q h p g keptSystem roomL"));
 add("no extra predecessors or independently chosen return",!/\bcanonical_exists\b|previous_columns|Classical\.choose|∃/.test(P.mask(body("SOURCE"))));
 for(const name of ["a","r","u","v","q","h","p"])add("same column7 physical extraction "+name,long.body.includes("have "+name+"c7 := actual_"));
 add("true A seventh shifted outer cut",long.body.includes("GCell (a 7) (a 6) (r 7) (carry a 7) (carry a (L - 6))"));
 add("true Q seventh shifted outer cut",long.body.includes("GCell (q 7) (q 6) (h 7) (carry q 7) (carry q (W - 6))"));
 add("same A8 shifted cuts",same.body.includes("GCell (a 8) (a 7) (r 8) (carry a 8) (carry a (L - 7))"));
 add("same A9 shifted cuts",same.body.includes("GCell (a 9) (a 8) (r 9) (carry a 9) (carry a (L - 8))"));
 add("same Q9 shifted cuts",same.body.includes("GCell (q 9) (q 8) (h 9) (carry q 9) (carry q (W - 8))"));
 add("q7 six excluded by actual eighth cells",long.body.includes("five_six_eighth_impossible")&&decl("SOURCE","five_six_eighth_impossible").type==="False");
 add("q7 eighteen exclusion uses actual band8",long.body.includes("following_zero_exit (h 8) (p 8) 9")&&long.body.includes("have g8 : g 8 = 9 := band8.1.1.1"));
 add("high q8 exclusion confined to q15/a9 branch",long.body.includes("rcases a7Modes with")&&long.body.includes("nine_continuation_from_system")&&same.binders.includes("(a7 : a 7 = 9)")&&same.binders.includes("(q7 : q 7 = 15)"));
 add("all high-q8 upstream cells from same maps",["have ac9 :=","have rc9 :=","have uc9 :=","have vc9 :=","mapA 9","mapR 9","mapU 9","mapV 9"].every(s=>same.body.includes(s)));
 add("high-q8 contradiction does not assume band9",same.body.lastIndexOf("high_reflected_ninth_impossible")>same.body.indexOf("intro band9")&&!decl("SOURCE","high_reflected_ninth_impossible").binders.includes("band"));
 const high=decl("SOURCE","high_reflected_ninth_impossible");
 for(const s of ["(rUpper : r ≤ 15)","(rc : Cell r u 0 1 rl ri)","(uc : Cell u v 1 1 ul ui)","(vc : Cell v q 0 1 vl vi)"])add("high q8 scalar exact inlet "+s,high.binders.includes(s));
 const low=decl("SOURCE","low_reflected_ninth_continuation");
 for(const s of ["(rUpper : r ≤ 14)","(vc : Cell v q 0 0 vl vi)","(qc : GCell q 8 h 0 0 ql qb qi)","(hc : Cell h p 1 0 hl hi)","(pc : Cell p 9 0 1 pl pi)"])add("conditional ninth scalar exact inlet "+s,low.binders.includes(s));
 add("changed reflected H9=0 retained",cont.body.includes("carry h (P - 9) = 0"));
 add("changed reflected P9=1 retained",cont.body.includes("carry p (P - 9) = 1"));
 add("ninth conclusion conditional on same full band",cont.body.includes("(GrowingCoupledNineAt W P q h p g 9 →"));
 add("two R9 alternatives remain",cont.body.includes("(r 9 = 9 ∨ r 9 = 14)"));
 add("Q9=1 continuation remains",cont.body.includes("q 9 = 1"));
 add("q7 ten family remains",data.body.includes("q 7 = 10 ∧ a 7 = 9"));
 add("q7 fifteen/A7zero family remains",data.body.includes("q 7 = 15")&&data.body.includes("a 7 = 0 ∧ carry a 8 = 0"));
 add("q7 fifteen/A7nine family remains",data.body.includes("a 7 = 9 ∧ carry a 8 = 1")&&data.body.includes("FifteenNineContinuationData L W P a r u v q h p g"));
 add("no new uniform exit upper bound",!data.body.includes("k ≤ 6")&&!data.body.includes("k < 7"));
 eq("same supply public args",supply.public_arguments,main.args);
 eq("same supply full parent type",norm(supply.parent_type),norm(parentMain.type));
 eq("same carry fields",supply.carry_fields.map(x=>x.text),F(decl("CORE","EightSeventeenCarryData").body).map(x=>x.field));
 eq("same older fields",supply.older_fields.map(x=>x.text),F(decl("OUTER","EightSeventeenOlderData").body).map(x=>x.field));
 eq("all22 continuation fields",supply.continuation_fields.map(x=>x.text),F(cont.body).map(x=>x.field));
 eq("full long fields",supply.long_fields.map(x=>x.text),F(data.body).map(x=>x.field));
 const peer=parse("PARENT_PEER"),pr=parse("PARENT_PEER_RECEIPT");
 eq("reused parent peer source",peer.selected.source,I.PARENT_SOURCE.identity);
 eq("reused parent peer full",peer.selected.full,I.PARENT_FULL.identity);
 eq("reused parent peer API",peer.selected.api,I.PARENT_API.identity);
 eq("parent peer source-only classification",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("parent peer receipt exact decision",pr.decision,I.PARENT_PEER.identity);
 const re=parse("AUTHOR_REPRODUCTION");
 eq("653 actual author checks reproduced",re.total,653);eq("all653 pass",re.passed,653);eq("author failures0",re.failed,0);eq("author report byte-exact",re.byte_exact,true);eq("author report whole identity",re.report,I.AUTHOR_REPORT.identity);
 return{schema:"p196.agent295.u17-fifteen-long.independent-checks.v1",status:"SOURCE_API_DATA_ONLY_UNCOMPILED",total:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),checks:C,counts:{public:inventory(pub),parent:inventory(pf),full:inventory(full)},execution:{cloud_js_text:true,host:0,native:0,provider:0,ref:0,enumeration:0}};
}