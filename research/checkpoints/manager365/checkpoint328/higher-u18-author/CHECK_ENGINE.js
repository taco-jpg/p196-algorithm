return function check(I){
 const H=Function(I.hash.body)(),P=Function(I.parser.body)();
 const A=Function(I.audits.body+";return audits;")(),F=Function(I.fields.body+";return fields;")();
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim(),clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const z=clean(d.declaration);return{...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 const get=k=>I[k].body,ds=scan(get("source")),own=ds.filter(d=>!d.private),find=n=>ds.find(d=>d.name===n);
 const api=JSON.parse(get("api")),inv=JSON.parse(get("inverse")),supply=JSON.parse(get("supply"));
 const pub=A(get("public"),P),full=A(get("full"),P),oldFull=A(get("parent_full"),P);
 const count=xs=>[xs.length,xs.reduce((s,x)=>s+x.args.length,0),xs.filter(x=>/\brfl\b/.test(x.proof)||(/constructor/.test(x.proof)&&/h\.carry_bounds/.test(x.proof))).length];
 const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 for(const[k,v]of Object.entries(I))add("Exact input identity "+k,same(H.ident(v.body),v.identity));
 add("One direct parent import",same([...get("source").matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenEighteenReturnIntersection"]));
 add("Six declarations four public two private",ds.length===6&&own.length===4&&ds.filter(d=>d.private).length===2);
 add("Public4/30/3",same(count(pub),[4,30,3]));add("Full299/2281/169",same(count(full),[299,2281,169]));
 add("Inherited295/2251/166",same(count(oldFull),[295,2251,166]));
 add("autoImplicit false",/^set_option autoImplicit false$/m.test(get("source")));
 add("async false",/^set_option Elab.async false$/m.test(get("source")));
 add("No unchecked declaration/tactic",!/\b(?:sorry|admit|native_decide|unsafe|implemented_by|bv_decide)\b|^\s*axiom\b/m.test(P.mask(get("source"))));
 add("No current by_contra",!/\bby_contra\b/.test(P.mask(get("source"))));
 add("Two established core applications",(get("source").match(/apply Classical\.byContradiction/g)||[]).length===2);
 add("No numeric execution",!/^#(?:eval|reduce)\b/m.test(get("source")));
 add("No new actual membership or choice",!/\bCanonical\b|Classical\.choose|\bactual196\b|∃/.test(P.mask(get("source"))));
 add("No reserved prefix/cases binder",!/(?:\(|\bhave\s+|\blet\s+)(?:prefix|cases)\s*:/.test(P.mask(get("source"))));
 add("No opaque decide use",!/\bdecide\b/.test(P.mask(get("source"))));
 for(const d of ds){
  const a=api.own.concat(api.private).find(x=>x.name===d.name);
  add("API full declaration "+d.name,!!a&&a.declaration===d.declaration);
  add("API full header "+d.name,!!a&&a.header===d.header);
  add("API full binder/arguments "+d.name,!!a&&a.binders===d.binders&&same(a.args,d.args)&&a.arity===d.arity);
  add("API full type/body "+d.name,!!a&&a.type===d.type&&a.body===d.body);
  add("API exact owner "+d.name,!!a&&a.owner===I.source.identity.git_blob);
  if(d.kind==="def")for(const arg of d.args)add("Definition bound parameter used "+d.name+"."+arg,new RegExp("\\b"+arg+"\\b").test(P.mask(d.body)));
 }
 for(const d of own){
  const b=pub.find(x=>x.query===d.qualified),f=full.find(x=>x.query===d.qualified);
  const type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  add("Unique public assertion "+d.name,pub.filter(x=>x.query===d.qualified).length===1);
  add("Full public binders/arguments "+d.name,!!b&&norm(b.binders)===norm(d.binders)&&same(b.args,d.args));
  add("Full public type/body "+d.name,!!b&&norm(b.type)===norm(type));
  add("Full proof expression "+d.name,!!b&&norm(b.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  add("Own namespace before assertion "+d.name,!!b&&b.opens.includes(d.namespace));
  add("Full new assertion literal "+d.name,!!b&&!!f&&b.block===f.block);
 }
 for(const[n,expected]of[["EighteenHighSixthCells",26],["EighteenHighSixthCases",6],["EighteenHighReturnData",3]]){
  const d=find(n),b=pub.find(x=>x.query===d.qualified),fields=F(d.body);
  const tail=b.type.slice(b.type.indexOf("↔")+1).trim(),af=F(tail.slice(1,-1));
  add("Full right-spine count "+n,fields.length===expected&&af.length===expected);
  fields.forEach((x,i)=>add("Full predicate clause "+n+"."+i,norm(x.text)===norm(af[i].text)));
 }
 const parent=scan(get("parent_source")).find(d=>d.name==="eighteen_return_intersection"),main=find("eighteen_high_return");
 add("Literal thirteen-input binders",main.binders===parent.binders&&main.arity===13);
 add("Same ordered thirteen parameters",same(main.args,parent.args)&&same(main.args,["L","W","P","a","r","u","v","q","h","p","g","b","old"]));
 add("Entire parent result first",norm(main.type)===norm("("+parent.type+") ∧ (13 ≤ q 6 → EighteenHighReturnData W P q h p g)"));
 add("One same parent application",(main.body.match(/\beighteen_return_intersection\b/g)||[]).length===1&&main.body.includes("eighteen_return_intersection L W P a r u v q h p g b old"));
 add("Retained constructor first",main.body.includes("refine ⟨retained, ?_⟩"));
 add("Condition only after retained result",main.body.includes("intro high")&&main.binders===parent.binders);
 for(const s of["have system := old.1","have ctx := system.2.2.1","higher_sixth_cells W P q h p g ctx exitData high","higher_sixth_cases W P q h p g cells"])add("Same original supply "+s,main.body.includes(s));
 const actual=find("higher_sixth_cells").body;
 for(const s of["have retained := old","have exited := old.1","have following := old.2.2.2.1","rcases alternatives with low | nine | upper","h 6 + 2 = q 6 ∧ carry q 7 = 1 ∧","have hLower : 11 ≤ h 6 := by omega","have hout : carry h 7 = 1 := by omega","have hback : carry h (P - 6) = 1 := by omega","p 6 + 23 = 2 * q 6 + carry h (P - 7)","g 5 = 2 + carry p (P - 6)","have coupled := ctx.2.2.2.2","have ag := coupled.2.2.1","carry_bounded g P ag.2.2.1 (P - 7) (by omega)"])add("Actual-cell join "+s,norm(actual).includes(norm(s)));
 const cf=F(find("EighteenHighSixthCells").body);
 add("Full exit data first",norm(cf[0].text)==="EighteenExitData W P q h p g");
 add("Full original guard retained",norm(cf[25].text)==="GuardedRColumn P g 6");
 const cbody=find("higher_sixth_cases").body;
 for(const word of["thirteen","fourteen","fifteen","sixteen","seventeen","eighteen"])add("Conditional case "+word,cbody.includes("intro "+word));
 for(const s of[
 "p 6 = 3 + carry h (P - 7)","p 6 = 5 + carry h (P - 7)","p 6 = 7 + carry h (P - 7)","p 6 = 9 + carry h (P - 7)","p 6 = 11 + carry h (P - 7)","p 6 = 13 + carry h (P - 7)",
 "g 6 = 7 + 2 * carry h (P - 7) + carry p (P - 7)","g 6 = 11 + 2 * carry h (P - 7) + carry p (P - 7)","g 6 = 15 + 2 * carry h (P - 7) + carry p (P - 7)","g 6 = 3 + 2 * carry h (P - 7) + carry p (P - 7)",
 "have zeroBits : carry h (P - 7) = 0 ∧ carry p (P - 7) = 0","have positive : 1 ≤ carry h (P - 7) + carry p (P - 7)","have rEight : nextColumns g P 6 = 8","have rFive : nextColumns g P 6 = 5","have oneBits : carry h (P - 7) = 1 ∧ carry p (P - 7) = 1","carry g (P - 6) = carry g (P - 7)"
 ])add("Symbolic restriction span "+s,norm(cbody).includes(norm(s)));
 add("Full LowGuard used",cbody.includes("rcases guarded with")&&cbody.includes("lowGuard"));
 add("Q13 andQ18 high iff clauses",cbody.split("have highIff :").length===3);
 add("Ground rw only in hypotheses",[...cbody.matchAll(/^\s*rw\s+(.+)$/gm)].every(m=>m[1].includes(" at inequality")));
 const data=find("EighteenHighReturnData").body;
 for(const s of["EighteenHighSixthCells W P q h p g","EighteenHighSixthCases P q h p g","∀ k returnIndex, 1 ≤ k →","GrowingCoupledLowExit W P q h p g (3 + k)","∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)","FirstGReturn P g (3 + k) returnIndex","RetainedPostReturn W P q h p g (3 + k) returnIndex","FirstGReturn P g 5 returnIndex","RetainedPostReturn W P q h p g 5 returnIndex","returnIndex = 6 ↔ 10 ≤ g 6","returnIndex ≠ 6 → 7 ≤ returnIndex","q 6 = 14 → returnIndex = 6","q 6 = 15 → returnIndex = 6","q 6 = 16 → 7 ≤ returnIndex","q 6 = 17 → 7 ≤ returnIndex"])add("Full supplied return clause "+s,norm(data).includes(norm(s)));
 for(const s of["intro k returnIndex positive exited before first","oldReturns k returnIndex positive exited before first","⟨kTwo, firstOriginal, postOriginal, firstFive, postFive, immediate, later⟩","exact immediate.trans criterion","exact ⟨⟨kTwo, firstOriginal, postOriginal, firstFive, postFive⟩,"])add("Same original return application "+s,norm(main.body).includes(norm(s)));
 add("No new return selection",!/\b(?:choose|obtain)\b|∃/.test(P.mask(main.body)));
 add("Supply record exact binders",supply.caller.binders===main.binders&&same(supply.caller.inputs,main.args));
 const owners={[I.parent_source.identity.git_blob]:get("parent_source"),[I.following_source.identity.git_blob]:get("following_source")};
 for(const d of api.used_source_declarations){
  const x=scan(owners[d.owner]).find(x=>x.name===d.name);
  add("Imported complete declaration "+d.name,!!x&&x.declaration===d.declaration);
  add("Imported exact binders/arguments "+d.name,!!x&&x.binders===d.binders&&same(x.args,d.args));
  add("Imported exact type/body "+d.name,!!x&&x.type===d.type&&x.body===d.body);
 }
 for(const d of api.inherited_complete_contracts){
  const b=oldFull.find(x=>x.query===d.qualified);
  add("Inherited complete assertion "+d.qualified,!!b&&"example "+b.block===d.complete_example);
  add("Inherited full type/arguments "+d.qualified,!!b&&norm(b.type)===norm(d.type)&&same(b.args,d.args));
 }
 add("Full inherited byte reconstruction",get("full")===inv.full.prepend+get("parent_full")+inv.full.append);
 add("Full inverse exact",get("full").slice(inv.full.prepend.length,-inv.full.append.length)===get("parent_full"));
 for(let i=0;i<oldFull.length;i++)add("Inherited audit literal "+i+": "+oldFull[i].query,full[i].block===oldFull[i].block);
 add("Ordered full axiom requests",same(queries(get("full")),queries(get("parent_full")).concat(queries(get("public")))));
 add("Exact public axiom requests",same(queries(get("public")),own.map(x=>x.qualified)));
 add("Canonical carry owner",!/\bFoldedDecimal\.carry\b/.test(get("full"))&&queries(get("full")).includes("DecimalDigits.carry"));
 let forward=get("partial");
 for(const[s,i]of inv.source_from_partial.spans.map((s,i)=>[s,i])){add("Unique source forward span "+i,forward.split(s.before).length===2);forward=forward.replace(s.before,s.after);}
 add("Partial-to-source exact forward",forward===get("source"));
 for(const[s,i]of inv.source_from_partial.spans.slice().reverse().map((s,i)=>[s,i])){add("Unique source reverse span "+i,forward.split(s.after).length===2);forward=forward.replace(s.after,s.before);}
 add("Partial source inverse exact",forward===get("partial"));
 add("One insertion plus two core andfour private-room spans",inv.source_from_partial.spans.length===7);
 add("No unneeded private room parameter",!find("higher_sixth_cells").args.includes("room")&&find("higher_sixth_cells").arity===9);
 const pre=scan(get("precompat_source"));
 for(const d of pre){const n=find(d.name);add("Exact prepared header "+d.name,n.header===(d.name==="higher_sixth_cells"?d.header.replace("(room : 6 < W) ",""):d.header));if(d.kind==="def")add("Precompat definition body retained "+d.name,n.body===d.body);if(!["higher_sixth_cells","higher_sixth_cases","eighteen_high_return"].includes(d.name))add("Precompat complete declaration retained "+d.name,n.declaration===d.declaration);}
 let repaired=get("precompat_source");for(const s of inv.compatibility.spans)repaired=repaired.replace(s.before,s.after);
 add("Exact two-site compatibility forward",repaired===get("preroom_source"));
 for(const s of inv.compatibility.spans.slice().reverse())repaired=repaired.replace(s.after,s.before);
 add("Exact two-site compatibility inverse",repaired===get("precompat_source"));
 let minimal=get("preroom_source");for(const s of inv.private_room_cleanup.spans){add("Unique private cleanup forward",minimal.split(s.before).length===2);minimal=minimal.replace(s.before,s.after);}
 add("Exact private cleanup forward",minimal===get("source"));
 for(const s of inv.private_room_cleanup.spans.slice().reverse()){add("Unique private cleanup reverse",minimal.split(s.after).length===2);minimal=minimal.replace(s.after,s.before);}
 add("Exact private cleanup inverse",minimal===get("preroom_source"));
 add("Existing Foundation four core examples",(get("foundation").match(/apply Classical\.byContradiction/g)||[]).length===4);
 add("Historical external failure distinct",get("external_log").includes(":29:3: error: unknown tactic")&&I.external_source.identity.git_blob!=="3b71d007d33c30fbd1c086b748ecd715c5669590");
 add("Original exact external line",get("external_source").split("\n")[28].trim()==="by_contra small");
 add("Public creation exact",inv.public_creation.body===get("public"));
 add("API counts exact",same(api.counts.public,count(pub))&&same(api.counts.full,count(full)));
 add("GrowingTenJoin source gap qualified",api.growing_join.standalone_defining_source_pin==="NOT_HELD_NOT_INVENTED");
 return{schema:"p196.agent390.u18-high-sixth.author-checks.v1",status:"SOURCE_ONLY_UNCOMPILED",comparisons:C.length,passed:C.filter(c=>c.pass).length,failed:C.filter(c=>!c.pass),checks:C,counts:{public:count(pub),full:count(full),inherited:count(oldFull)},qualification:"Text/source/API/inverse comparisons only; not Lean elaboration or arithmetic enumeration.",execution:{cloud_js_text_data:true,lean:false,native:false,host:false,provider:false,ref:false,enumeration:false}};
};