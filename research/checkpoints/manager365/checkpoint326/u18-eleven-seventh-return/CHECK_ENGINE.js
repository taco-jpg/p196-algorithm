return function check(I){
 const H=Function(I.hash.body)(),S=Function(I.scanner.body)(),P=Function(I.parser.body)();
 const F=Function(I.fields.body+";return fields;")(),C=[];
 const add=(name,pass)=>C.push({name,pass:!!pass}),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim(),clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const get=k=>I[k].body,scan=k=>S.scan(get(k)),decl=(k,n)=>scan(k).find(d=>d.name===n);
 const blocks=k=>P.blocks(get(k)).map(b=>({...b,opens:[...new Set(b.opens)]}));
 const inventory=k=>{const b=blocks(k);return[b.length,b.reduce((n,b)=>n+b.args.length,0),b.filter(x=>/\b(?:Iff\.)?rfl\b/.test(x.proof)||(/constructor/.test(x.proof)&&/h\.carry_bounds/.test(x.proof))).length];};
 for(const[k,v]of Object.entries(I))add("whole input "+k,same(H.ident(v.body),v.identity));
 const ds=scan("source"),own=ds.filter(d=>!d.private),pub=blocks("public"),full=blocks("full"),parent=blocks("parent_full");
 const api=JSON.parse(get("api")),inv=JSON.parse(get("inverse")),supply=JSON.parse(get("supply"));
 add("exact10 declarations",ds.length===10);
 add("six public andfour private",own.length===6&&ds.filter(d=>d.private).length===4);
 add("only exact parent import",same([...get("source").matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenEighteenReturnIntersection"]));
 add("autoImplicit false",/^set_option autoImplicit false$/m.test(get("source")));
 add("async false",/^set_option Elab.async false$/m.test(get("source")));
 add("sourceonly marker",get("source").includes("SOURCE_ONLY_UNCOMPILED"));
 add("no unchecked bypass",!/\b(?:sorry|admit|native_decide|unsafe|implemented_by|bv_decide)\b|^\s*axiom\b/m.test(P.mask(get("source"))));
 add("no new actual theorem or existential",!/\bCanonical\b|Classical\.choose|\bactual196\b|∃/.test(P.mask(get("source"))));
 const main=decl("source","eighteen_eleven_delayed_return"),old=decl("parent_source","eighteen_return_intersection");
 add("literal13inputbinders",main.binders===old.binders&&main.arity===13);
 add("exactorderedinputs",same(main.args,old.args)&&same(main.args,["L","W","P","a","r","u","v","q","h","p","g","b","old"]));
 add("wholeparenttypefirst",norm(main.type)===norm("("+old.type+") ∧ (q 6 = 11 → EighteenElevenSeventhData W P q h p g)"));
 add("one parent call",(main.body.match(/\beighteen_return_intersection\b/g)||[]).length===1);
 add("same full parent application",norm(main.body).includes("eighteen_return_intersection L W P a r u v q h p g b old"));
 add("retained first constructor",main.body.includes("refine ⟨retained, ?_⟩"));
 add("q611 conditional only",main.body.includes("intro eleven"));
 add("internal room",["have system := old.1","have width := system.2.1","have originalRoom := system.1","have room : 7 < W := by omega","have ctx := system.2.2.1"].every(x=>main.body.includes(x)));
 add("no parent source mutation",same(api.parents.intersection.source,I.parent_source.identity));
 add("fullhigherresidualparent",decl("parent_source","EighteenReturnIntersectionData").body.includes("(13 ≤ q 6 ∧ q 6 ≤ 18)"));
 for(const d of ds){
  const a=(d.private?api.private:api.own).find(x=>x.name===d.name);
  add("APIentry "+d.name,!!a);
  for(const k of ["kind","qualified","namespace","arity","private"])add("API "+d.name+" "+k,same(a[k],d[k]));
  for(const k of ["header","binders","type","body","declaration"])add("API "+d.name+" "+k,norm(a[k])===norm(clean(d[k])));
  add("API "+d.name+" args",same(a.args,d.args));
  add("API "+d.name+" actualsourceoffset",get("source").slice(a.offset,a.offset+clean(d.declaration).length)===clean(d.declaration));
 }
 for(const a of api.used_source_declarations){
  const k=a.owner===I.parent_source.identity.git_blob?"parent_source":"parent_return_source",d=decl(k,a.name);
  add("usedowner "+a.name,a.owner===I[k].identity.git_blob);
  for(const key of ["header","binders","type","body"])add("usedliteral "+a.name+" "+key,norm(a[key])===norm(clean(d[key])));
  add("usedargs "+a.name,same(a.args,d.args));
 }
 for(const a of api.inherited_complete_contracts){
  const b=parent.find(x=>x.query===a.qualified);
  add("inheritedcontract "+a.qualified,!!b&&b.block===a.complete_example&&b.type===a.type&&b.binders===a.binders&&same(b.args,a.args));
  add("inheritedrequest "+a.qualified,get("parent_full").includes("#print axioms "+a.qualified));
 }
 for(const[n,count]of[["EighteenElevenSeventhCells",30],["ElevenTwoSeventhPorts",18],["ElevenZeroSeventhPorts",14],["ElevenOneSeventhPorts",16]])add("exactflatfieldcount "+n,F(decl("source",n).body).length===count);
 const vars=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f"];
 for(const d of own.filter(x=>x.kind==="def")){
  const tokens=new Set(P.mask(d.body).match(/[A-Za-z_][A-Za-z0-9_']*/g)||[]);
  add("boundphysicalvariables "+d.name,vars.every(v=>!tokens.has(v)||d.args.includes(v)));
 }
 const cell=decl("source","EighteenElevenSeventhCells"),cp=decl("source","actual_eleven_seventh_cells");
 const fld=F(cell.body).map(x=>norm(x.field));
 add("cells retain whole old q611 ports",fld[0]==="EighteenElevenFollowingPorts W P q h p g");
 add("cells retain full growing transition",fld[1]==="GrowingAdjacentTransition W q h 7");
 add("actual q8 inlet not reset",fld[12]==="carry q 8 = (q 7 + 1) / 10");
 add("actual q7 reflected quotient",fld[13]==="carry q (W - 7) = (q 7 + carry q (W - 8)) / 10");
 add("true normalized growing equation",fld[14]==="h 7 + 10 * carry q 8 = q 7 + 2 + carry q (W - 7)");
 add("true H ordinary quotient",fld[15]==="carry h 8 = (h 7 + 1) / 10");
 add("true P ordinary quotient",fld[16]==="carry p 8 = (p 7 + carry p 7) / 10");
 add("H true reflected quotient",fld[17]==="carry h (P - 7) = (h 7 + carry h (P - 8)) / 10");
 add("P true reflected quotient",fld[18]==="carry p (P - 7) = (p 7 + carry p (P - 8)) / 10");
 add("full nongrowing H equation",fld[19]==="p 7 + 10 * (carry h 8 + carry h (P - 7)) = 2 * h 7 + 1 + carry h (P - 8)");
 add("full nongrowing P equation",fld[20]==="g 7 + 10 * (carry p 8 + carry p (P - 7)) = 2 * p 7 + carry p 7 + carry p (P - 8)");
 add("G outer quotient retained",fld[23]==="carry g (P - 6) = (g 6 + carry g (P - 7)) / 10");
 add("G inner quotient retained",fld[24]==="carry g (P - 7) = (g 7 + carry g (P - 8)) / 10");
 add("G full shifted equation",fld[25]==="nextColumns g P 7 + 10 * (carry g 8 + carry g (P - 6)) = g 7 + g 6 + carry g (P - 7)");
 add("same previous R equation",fld[26]==="nextColumns g P 6 = g 6 + g 5 + carry g (P - 6)");
 add("actual R ordinary inlet",fld[27]==="carry (nextColumns g P) 6 = 1"&&fld[28]==="carry (nextColumns g P) 7 = (nextColumns g P 6 + 1) / 10");
 add("whole guarded R7",fld[29]==="GuardedRColumn P g 7");
 for(const[name,count]of[["same_growing_adjacent_transition",1],["folded_carry_transition",5],["next_column_no_overflow",2],["next_column_overflow_interior",1],["carry_bounded",5],["guarded_r_column",1]])add("actual helper call count "+name,(cp.body.match(new RegExp("\\b"+name+"\\b","g"))||[]).length===count);
 for(const fragment of ["same_growing_adjacent_transition W P q h p g 7 ctx","guarded_r_column P g 7 ag gend guard","rcases coupled with ⟨ah, ap, ag, hend, pend, gend, hp, pg, guard⟩","qOuter : W - 7 + 1 = W - 6","inner : P - 1 - 7 = P - 8","inner6 : P - 1 - 6 = P - 7","outer : P - 7 + 1 = P - 6"])add("actual complete supply "+fragment,norm(cp.body).includes(fragment));
 const two=decl("source","ElevenTwoSeventhPorts"),zero=decl("source","ElevenZeroSeventhPorts"),one=decl("source","ElevenOneSeventhPorts"),data=decl("source","EighteenElevenSeventhData");
 add("strict mode2 g6one",norm(two.body).startsWith("g 5 = 2 ∧ g 6 = 1 ∧"));
 add("mode2 p4 g9",norm(two.body).includes("p 7 ≤ 4 ∧ g 7 ≤ 9"));
 add("mode2 no immediatecarry",norm(two.body).includes("carry p 8 = 0 ∧ carry p (P - 7) = 0 ∧ carry g 8 = 0"));
 add("mode2 actual innerR specialnine",norm(two.body).endsWith("(g 7 = 8 → carry (nextColumns g P) (P - 7) = 1)"));
 add("mode0 full coefficients",norm(zero.body).includes("(h 7 = 1 ∨ h 7 = 2 ∨ h 7 = 4 ∨ h 7 = 9)"));
 add("mode0 guard range",norm(zero.body).includes("9 ≤ g 7 ∧ g 7 ≤ 14"));
 add("mode0 exact criterion",norm(zero.body).includes("(10 ≤ g 7 ↔ h 7 = 2 ∨ (h 7 = 1 ∧ carry p (P - 8) = 1))"));
 add("mode0 reflected delayed9 ports",norm(zero.body).endsWith("(g 7 = 9 → carry g (P - 7) = 1 ∧ carry g (P - 8) = 1)"));
 add("mode1 guard range",norm(one.body).includes("(g 7 ≤ 4 ∨ g 7 = 9 ∨ (10 ≤ g 7 ∧ g 7 ≤ 13) ∨ g 7 = 18)"));
 add("mode1 exact criterion",norm(one.body).endsWith("(10 ≤ g 7 ↔ (h 7 = 6 ∧ carry p (P - 8) = 1) ∨ h 7 = 7 ∨ h 7 = 8)"));
 add("allthree modes retained",["(g 5 = 0 → ElevenZeroSeventhPorts P h p g)","(g 5 = 1 → ElevenOneSeventhPorts P h p g)","(g 5 = 2 → ElevenTwoSeventhPorts P h p g)"].every(x=>norm(data.body).includes(x)));
 add("same full return records",["FirstGReturn P g (3 + k) returnIndex","RetainedPostReturn W P q h p g (3 + k) returnIndex","FirstGReturn P g 5 returnIndex","RetainedPostReturn W P q h p g 5 returnIndex"].every(x=>norm(data.body).includes(x)));
 add("universal supplied return",norm(data.body).includes("∀ k returnIndex, 1 ≤ k → GrowingCoupledLowExit W P q h p g (3 + k) → (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) → FirstGReturn P g (3 + k) returnIndex →"));
 add("exact immediate-return criterion",norm(data.body).includes("(returnIndex = 7 ↔ 10 ≤ g 7)"));
 add("exact delayed-return alternative",norm(data.body).includes("(returnIndex ≠ 7 → 8 ≤ returnIndex)"));
 add("mode2 suppliedreturn8",norm(data.body).endsWith("(g 5 = 2 → 8 ≤ returnIndex)"));
 add("old suppliedreturn applied once",norm(main.body).includes("oldReturns k returnIndex positive exited before first"));
 add("genuine before-return port",norm(main.body).includes("firstFive.2.2.2.2.2 7 (by omega) later"));
 add("no new first-return selection",!/Classical\.choose|choose\s|obtain.*∃/.test(main.body));
 for(let i=0;i<own.length;i++){
  const d=own[i],b=pub[i];add("publicquery "+d.name,b.query===d.qualified);
  add("publicbinders "+d.name,norm(b.binders)===norm(d.binders));
  add("publicargs "+d.name,same(b.args,d.args));
  add("publicnamespace "+d.name,b.opens.includes(d.namespace));
  if(d.kind==="def"){
   add("publicfullbody "+d.name,norm(b.type)===norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")"));
   add("publicbodyproof "+d.name,norm(b.proof)==="exact Iff.rfl");
  }else{
   add("publicfulltype "+d.name,norm(b.type)===norm(d.type));
   add("publicexactapplication "+d.name,norm(b.proof)==="exact "+d.qualified+" "+d.args.join(" "));
  }
 }
 add("public6/37/5",same(inventory("public"),[6,37,5]));
 add("full301/2288/171",same(inventory("full"),[301,2288,171]));
 add("parent295/2251/166",same(inventory("parent_full"),[295,2251,166]));
 add("exact full forward",get("full")===inv.full.prepend+get("parent_full")+inv.full.append);
 add("exact full inverse",get("full").slice(inv.full.prepend.length,get("full").length-inv.full.append.length)===get("parent_full"));
 add("only appended imports removed",inv.full.append==="\n"+get("public").replace(/^import [^\n]+\n/gm,""));
 for(let i=0;i<parent.length;i++)add("whole inherited assertion "+i,parent[i].block===full[i].block&&parent[i].query===full[i].query&&same(parent[i].args,full[i].args));
 for(let i=0;i<pub.length;i++)add("whole appended assertion "+i,pub[i].block===full[parent.length+i].block&&pub[i].query===full[parent.length+i].query);
 const queries=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());
 add("full exact query stream",same(queries(get("full")),queries(get("parent_full")).concat(queries(get("public")))));
 add("full namespace carry correction preserved",!/\bFoldedDecimal\.carry\b/.test(get("full")));
 let replay=get("partial");for(const s of inv.source_from_partial.spans){add("one literal insertion forwardunique",replay.split(s.before).length===2);replay=replay.replace(s.before,s.after);}
 add("source forward exact",replay===get("source"));
 for(const s of inv.source_from_partial.spans.slice().reverse()){add("one literal insertion backwardunique",replay.split(s.after).length===2);replay=replay.replace(s.after,s.before);}
 add("source inverse exact",replay===get("partial"));
 for(const d of scan("partial")){const x=ds.find(x=>x.name===d.name);add("whole partial declaration "+d.name,clean(x.declaration)===clean(d.declaration));}
 add("one insertion only",inv.source_from_partial.spans.length===1);
 add("public complete creation",inv.public_creation.body===get("public"));
 add("supply13 same arguments",same(supply.caller.inputs,main.args));
 add("supply exact original binders",supply.caller.binders===main.binders);
 add("growingJoin custody limitation retained",api.growing_join.standalone_defining_source_pin==="NOT_HELD_NOT_INVENTED");
 return{schema:"p196.agent295.u18-eleven-seventh.author-checks.v1",status:"SOURCE_ONLY_UNCOMPILED",comparisons:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),checks:C,counts:{public:inventory("public"),full:inventory("full")},scope:"Text/source/API/inverse comparisons, not Lean execution or a mathematical enumeration.",execution:{cloud_js:true,host:false,native:false,provider_replay:false,ref:false,enumeration:false}};
};