return function review(I) {
 const H=Function(I.hash.body)(),P=Function(I.review_parser.body)();
 const A=Function(I.review_audits.body+";return audits;")(),F=Function(I.review_fields.body+";return fields;")();
 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),norm=s=>P.mask(s).replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const z=clean(d.declaration);return{...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 const get=k=>I[k].body,ds=scan(get("source")),own=ds.filter(d=>!d.private),def=n=>ds.find(d=>d.name===n);
 const pub=A(get("public"),P),full=A(get("full"),P),oldFull=A(get("parent_full"),P);
 const api=JSON.parse(get("api")),inv=JSON.parse(get("inverse")),supply=JSON.parse(get("supply"));
 const carrier=JSON.parse(get("author_complete")),receipt=JSON.parse(get("author_receipt"));
 const inventory=b=>[b.length,b.reduce((s,x)=>s+x.args.length,0),b.filter(x=>/\brfl\b/.test(x.proof)||(/constructor/.test(x.proof)&&/h\.carry_bounds/.test(x.proof))).length];
 const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const endpoint=def("eighteen_eleven_delayed_return"),parent=scan(get("parent_source")).find(d=>d.name==="eighteen_return_intersection");
 for(const [key,v]of Object.entries(I))add("Whole input identity: "+key,same(H.ident(v.body),v.identity));
 add("Author complete exact pin",I.author_complete.identity.git_blob==="e2d199b176fafac137a8271cb9a4fa1371e40e7f");
 add("Author complete/receipt join",same(receipt.complete,I.author_complete.identity));
 add("All sixteen original author members",carrier.records.length===16&&receipt.member_count===16);
 for(const r of carrier.records){
  add("Original whole member: "+r.path,same(H.ident(r.body),r.identity));
  const join=receipt.members.find(m=>m.path===r.path);
  add("Original receipt member: "+r.path,!!join&&["bytes","sha256","git_blob"].every(k=>join[k]===r.identity[k])&&join.whole_read_rehashed===true);
 }
 add("Only exact parent import",same([...get("source").matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenEighteenReturnIntersection"]));
 add("Ten definitions/theorems and exact visibility",ds.length===10&&own.length===6&&ds.filter(d=>d.private).length===4);
 add("Public inventory six/37/five",same(inventory(pub),[6,37,5]));
 add("Inherited inventory 295/2251/166",same(inventory(oldFull),[295,2251,166]));
 add("Full inventory 301/2288/171",same(inventory(full),[301,2288,171]));
 add("Source autoImplicit false",/^set_option autoImplicit false$/m.test(get("source")));
 add("Source async false",/^set_option Elab.async false$/m.test(get("source")));
 add("No unchecked proof shortcut",!/\b(?:sorry|admit|native_decide|unsafe|implemented_by|bv_decide)\b|^\s*axiom\b/m.test(P.mask(get("source"))));
 add("No new actual membership or existential choice",!/\bCanonical\b|\bactual196\b|Classical\.choose|∃/.test(P.mask(get("source"))));
 add("No new numeric execution command",!/^#(?:eval|reduce)\b/m.test(get("source")));
 add("No reserved prefix binder/local",!/(?:\(|\bhave\s+|\blet\s+)prefix\s*:/.test(P.mask(get("source"))));
 for(const d of ds){
  const a=api.own.concat(api.private).find(x=>x.name===d.name);
  add("API declaration complete: "+d.name,!!a&&clean(a.declaration)===d.declaration);
  add("API header complete: "+d.name,!!a&&a.header===d.header);
  add("API ordered arguments: "+d.name,!!a&&same(a.args,d.args)&&a.arity===d.arity);
  add("API type complete: "+d.name,!!a&&a.type===d.type);
  add("API body complete: "+d.name,!!a&&clean(a.body)===d.body);
  add("API source owner: "+d.name,!!a&&a.owner===I.source.identity.git_blob);
  if(d.kind==="def"){
   const body=P.mask(d.body);
   for(const arg of d.args)add("Defined parameter used: "+d.name+"."+arg,new RegExp("\\b"+arg+"\\b").test(body));
  }
 }
 for(const d of own){
  const b=pub.find(b=>b.query===d.qualified),tail=full.find(b=>b.query===d.qualified);
  add("Unique new public assertion: "+d.name,pub.filter(b=>b.query===d.qualified).length===1);
  add("Public full binders: "+d.name,!!b&&norm(b.binders)===norm(d.binders));
  add("Public exact argument order: "+d.name,!!b&&same(b.args,d.args));
  const type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  add("Public full type/body: "+d.name,!!b&&norm(b.type)===norm(type));
  add("Public proof expression: "+d.name,!!b&&norm(b.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  add("Own namespace before assertion: "+d.name,!!b&&b.opens.includes(d.namespace));
  add("New full assertion literal: "+d.name,!!b&&!!tail&&b.block===tail.block);
 }
 add("Entire inherited full bytes preserved",get("full")===inv.full.prepend+get("parent_full")+inv.full.append);
 add("Full inverse recovers exact parent",get("full").slice(inv.full.prepend.length,-inv.full.append.length)===get("parent_full"));
 add("Full identities exact",same(inv.full.before,I.parent_full.identity)&&same(inv.full.after,I.full.identity));
 for(let i=0;i<oldFull.length;i++)add("Inherited full contract retained "+(i+1)+": "+oldFull[i].query,full[i].block===oldFull[i].block);
 add("Exact complete axiom query stream",same(queries(get("full")),queries(get("parent_full")).concat(queries(get("public")))));
 add("All public axiom names are full qualified",same(queries(get("public")),own.map(d=>d.qualified)));
 add("No private axiom assertion",queries(get("public")).every(q=>!ds.filter(d=>d.private).some(d=>d.qualified===q)));
 add("Canonical carry owner remains DecimalDigits",!/\bFoldedDecimal\.carry\b/.test(get("full"))&&queries(get("full")).includes("DecimalDigits.carry"));
 add("Only one additive source insertion",inv.source_from_partial.spans.length===1);
 let fwd=get("partial");for(const s of inv.source_from_partial.spans){add("Source insertion unique",fwd.split(s.before).length===2);fwd=fwd.replace(s.before,s.after);}
 add("Exact source forward reconstruction",fwd===get("source"));
 let back=get("source");for(const s of inv.source_from_partial.spans.slice().reverse()){add("Source inverse unique",back.split(s.after).length===2);back=back.replace(s.after,s.before);}
 add("Exact source inverse reconstruction",back===get("partial"));
 for(const d of scan(get("partial")))add("Original partial declaration literal: "+d.name,def(d.name).declaration===d.declaration);
 add("Public creation body exact",inv.public_creation.body===get("public"));
 add("All thirteen parent binders literal",endpoint.binders===parent.binders&&endpoint.arity===13);
 add("Same ordered thirteen inputs",same(endpoint.args,parent.args)&&same(endpoint.args,["L","W","P","a","r","u","v","q","h","p","g","b","old"]));
 add("Whole old conclusion first",norm(endpoint.type)===norm("("+parent.type+") ∧ (q 6 = 11 → EighteenElevenSeventhData W P q h p g)"));
 add("Exactly one original supplier call",(endpoint.body.match(/\beighteen_return_intersection\b/g)||[]).length===1);
 add("Same original supplier arguments",endpoint.body.includes("eighteen_return_intersection L W P a r u v q h p g b old"));
 add("Retained first constructor",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 add("No added caller room or q611 premise",endpoint.binders===parent.binders&&endpoint.body.includes("intro eleven"));
 for(const x of ["have system := old.1","have width := system.2.1","have originalRoom := system.1","have room : 7 < W := by omega","have ctx := system.2.2.1","have following := exitData.2.2.2.1","have ports := (elevenData eleven).2"])add("Original supply: "+x,endpoint.body.includes(x));
 add("Supply record exact original header",supply.caller.binders===endpoint.binders&&same(supply.caller.inputs,endpoint.args));
 const ownerMap={ [I.parent_source.identity.git_blob]:get("parent_source"),[I.parent_return_source.identity.git_blob]:get("parent_return_source")};
 for(const d of api.used_source_declarations){
  const found=scan(ownerMap[d.owner]).find(x=>x.name===d.name);
  add("Used source declaration exact: "+d.name,!!found&&found.declaration===clean(d.declaration));
  add("Used source type/argument exact: "+d.name,!!found&&found.type===d.type&&same(found.args,d.args));
 }
 for(const x of api.inherited_complete_contracts){
  const b=oldFull.find(b=>b.query===x.qualified);
  add("Imported complete owner contract: "+x.qualified,!!b&&"example "+b.block===x.complete_example);
  add("Imported exact type/argument: "+x.qualified,!!b&&norm(b.binders)===norm(x.binders)&&norm(b.type)===norm(x.type)&&same(b.args,x.args));
 }
 const actual=def("actual_eleven_seventh_cells").body;
 const snippets=[
 "have retained := old","have width := ctx.1","have aq := ctx.2.1","have coupled := ctx.2.2.2.2",
 "rcases coupled with ⟨ah, ap, ag, hend, pend, gend, hp, pg, guard⟩",
 "same_growing_adjacent_transition W P q h p g 7 ctx (by omega) room",
 "have qOuter : W - 7 + 1 = W - 6 := by omega",
 "rw [previous, qOuter, q11, qlow7, qback6] at qEquation",
 "h 7 + 10 * carry q 8 = q 7 + 2 + carry q (W - 7)",
 "carry q 8 = (q 7 + 1) / 10","by_cases atNine : q 7 = 9",
 "folded_carry_transition q W 7 room aq.2.2.2.1",
 "folded_carry_transition h P 7 (by omega) ah.2.2.2.1",
 "folded_carry_transition p P 7 (by omega) ap.2.2.2.1",
 "folded_carry_transition g P 7 (by omega) ag.2.2.2.1",
 "folded_carry_transition g P 6 (by omega) ag.2.2.2.1",
 "next_column_no_overflow h P 7 (by omega) ah.2.2.2.1 hend",
 "next_column_no_overflow p P 7 (by omega) ap.2.2.2.1 pend",
 "next_column_overflow_interior g P 7 (by omega) (by omega) ag.2.2.2.1 gend",
 "have outer : P - 7 + 1 = P - 6 := by omega",
 "carry g 8 = g 7 / 10",
 "nextColumns g P 6 = g 6 + g 5 + carry g (P - 6)",
 "guarded_r_column P g 7 ag gend guard (by omega)"
 ];
 snippets.forEach((s,i)=>add("True same-map join "+(i+1),norm(actual).includes(norm(s)),s));
 for(const n of ["q","h","p","g"])add("Actual carry bound "+n,actual.includes("carry_bounded "+n+" "));
 const names=["EighteenElevenSeventhCells","ElevenTwoSeventhPorts","ElevenZeroSeventhPorts","ElevenOneSeventhPorts"];
 const expectedCounts=[30,18,14,16];
 for(let k=0;k<names.length;k++){
  const d=def(names[k]),f=F(d.body),b=pub.find(x=>x.query===d.qualified);
  const pbody=b.type.slice(b.type.indexOf("↔")+1).trim();
  const stripped=pbody[0]==="("?pbody.slice(1,-1):pbody;
  const af=F(stripped);
  add("Complete field count "+names[k],f.length===expectedCounts[k]&&af.length===f.length);
  f.forEach((v,i)=>add("Full field "+names[k]+"."+(i+1),norm(v.text)===norm(af[i]?.text||"")));
 }
 const cells=F(def("EighteenElevenSeventhCells").body);
 add("Cells preserve whole previous following record first",norm(cells[0].text)==="EighteenElevenFollowingPorts W P q h p g");
 const threeMaps={
   eleven_two_seventh:["have hLower : 9 ≤ h 7 := by omega","have pUpper : p 7 ≤ 4 := by omega","have pback : carry p (P - 7) = 0 := by omega","have g6one : g 6 = 1 := by omega","have gUpper : g 7 ≤ 9 := by omega"],
   eleven_zero_seventh:["have gBounds : 9 ≤ g 7 ∧ g 7 ≤ 14 := by","have hModes : h 7 = 1 ∨ h 7 = 2 ∨ h 7 = 4 ∨ h 7 = 9 := by","have gPrevious : carry g (P - 6) = carry g (P - 7) := by omega"],
   eleven_one_seventh:["have hLower : 4 ≤ h 7 := by","have gPrevious : carry g (P - 6) = 0 := by omega","have gCases : g 7 ≤ 4 ∨ g 7 = 9 ∨","have atEight : h 7 = 8 →"]
 };
 for(const[n,ss]of Object.entries(threeMaps)){const b=def(n).body;ss.forEach((s,i)=>add("Mode derivation "+n+"."+(i+1),norm(b).includes(norm(s)),s));add("Mode selects existing disjunction "+n,b.includes("rcases modes with zeroMode | oneMode | twoMode"));add("Mode uses full guard "+n,b.includes("rcases guarded with")&&b.includes("lowGuard"));}
 const data=def("EighteenElevenSeventhData");
 add("Complete data five outer fields including forall",F(data.body).length===5);
 for(const s of ["EighteenElevenSeventhCells W P q h p g","g 5 = 0 → ElevenZeroSeventhPorts P h p g","g 5 = 1 → ElevenOneSeventhPorts P h p g","g 5 = 2 → ElevenTwoSeventhPorts P h p g","∀ k returnIndex, 1 ≤ k →","FirstGReturn P g (3 + k) returnIndex","RetainedPostReturn W P q h p g (3 + k) returnIndex","FirstGReturn P g 5 returnIndex","RetainedPostReturn W P q h p g 5 returnIndex","returnIndex = 7 ↔ 10 ≤ g 7","g 5 = 2 → 8 ≤ returnIndex"])add("Complete same-return data: "+s,norm(data.body).includes(norm(s)));
 const returnJoins=[
 "intro k returnIndex positive exited before first",
 "oldReturns k returnIndex positive exited before first",
 "have lower : 7 ≤ returnIndex := inherited.2.2.1 eleven",
 "have high := firstFive.2.2.2.2.1",
 "simpa only [same] using high",
 "have gout : carry g 8 = 1 := by omega",
 "firstFive.2.2.2.2.2 7 (by omega) later",
 "exact immediate.trans criterion",
 "exact ⟨⟨kTwo, firstOriginal, postOriginal, firstFive, postFive⟩,"
 ];
 returnJoins.forEach((s,i)=>add("Same supplied return join "+(i+1),norm(endpoint.body).includes(norm(s)),s));
 add("No return replacement",!/\b(?:choose|obtain)\b|∃/.test(P.mask(endpoint.body)));
 add("Delayed boundary retained",endpoint.body.includes("have later : returnIndex ≠ 7 → 8 ≤ returnIndex := by omega"));
 add("No whole u18 exclusion",!/(?:q\s+6\s*≠\s*11|False\s*:=)/.test(endpoint.header));
 const providerDecls={
  growing: ["SameGrowingCoupledContext","GrowingAdjacentTransition","same_growing_adjacent_transition"],
  coupled:["SameCoupledContext"],
  first:["FirstGReturn","GuardedRColumn","guarded_r_column"],
  system:["EightEntrySystem"]
 };
 for(const[key,ns]of Object.entries(providerDecls))for(const name of ns){
  const d=scan(get(key)).find(x=>x.name===name),b=oldFull.find(x=>x.query===d.qualified);
  const dt=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  const typed=s=>norm(name==="GuardedRColumn"?s.replace("let R := nextColumns g P\n","let R := nextColumns g P; "):s);
  add("Original source owner type "+d.qualified,!!b&&typed(dt)===typed(b.type));
  add("Original source owner arguments "+d.qualified,!!b&&same(b.args,d.args));
 }
 add("GrowingTenJoin source gap not invented",api.growing_join.standalone_defining_source_pin==="NOT_HELD_NOT_INVENTED");
 const foundation=get("foundation");
 add("Canonical recursive carry owner literal",foundation.includes("def carry (q : Nat → Nat) : Nat → Nat\n| 0 => 0\n| i+1 => (q i + carry q i) / 10")||/def carry\s*\(q\s*:\s*Nat\s*→\s*Nat\)\s*:\s*Nat\s*→\s*Nat\s*\|\s*0\s*=>\s*0\s*\|\s*i\s*\+\s*1\s*=>\s*\(q i\s*\+\s*carry q i\)\s*\/\s*10/.test(foundation));
 const peer=JSON.parse(get("parent_peer_decision"));
 add("Closed parent decision reused",JSON.stringify(peer).includes("PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED")&&JSON.stringify(peer).includes(I.parent_source.identity.git_blob));
 const authorInputs=JSON.parse(get("author_inputs")).entries;
 const AI=Object.fromEntries(authorInputs.map(e=>[e.key,I["author_"+e.key]]));
 const authorReport=Function(get("author_checker"))()(AI);
 add("Author640 report reproduced byte exact",JSON.stringify(authorReport,null,2)+"\n"===get("author_checks"));
 add("Author640 checks separate from Lean",authorReport.comparisons===640&&authorReport.passed===640&&authorReport.failed.length===0);
 return {schema:"p196.agent390.u18-eleven-seventh.independent-checks.v1",status:"SOURCE_API_SCOPE_ONLY_UNCOMPILED",comparisons:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,counts:{public:inventory(pub),full:inventory(full),inherited:inventory(oldFull)},author_reproduction:{comparisons:authorReport.comparisons,passed:authorReport.passed,byte_exact:JSON.stringify(authorReport,null,2)+"\n"===get("author_checks")},execution:{cloud_js_text_data:true,lean:false,native:false,host:false,provider:false,ref:false,enumeration:false}};
};