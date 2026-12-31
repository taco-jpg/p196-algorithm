return function review(I) {
 const H=Function(I.hash.body)(), S=Function(I.scanner.body)(), P=Function(I.parser.body)();
 const F=Function(I.fields.body+";return fields;")();
 const c=[], add=(name,pass,detail)=>c.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y), norm=s=>P.mask(s).replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const get=k=>I[k].body, fields=s=>F(s).map(x=>x.field);
 const decl=(k,n)=>S.scan(get(k)).find(d=>d.name===n);
 const audit=k=>P.blocks(get(k)).map(b=>({...b,opens:[...new Set(b.opens)]}));
 const inventory=k=>{const a=audit(k);return[a.length,a.reduce((s,b)=>s+b.args.length,0),a.filter(b=>/\b(?:Iff\.)?rfl\b/.test(b.proof)||(/constructor/.test(b.proof)&&/h\.carry_bounds/.test(b.proof))).length];};
 for(const [k,v]of Object.entries(I))add("exact whole input "+k,eq(H.ident(v.body),v.identity));
 const author=JSON.parse(get("author_complete")), receipt=JSON.parse(get("author_receipt"));
 for(const r of author.records){
  add("author member rehash "+r.path,eq(H.ident(r.body),r.identity));
  const rr=receipt.members.find(x=>x.path===r.path);
  add("author receipt member "+r.path,!!rr&&eq(rr.identity,r.identity));
 }
 add("author receipt full carrier identity",eq(receipt.complete,I.author_complete.identity));
 add("author source selected identity",eq(author.selected.source,I.source.identity));
 add("author public selected identity",eq(author.selected.public,I.public.identity));
 add("author full selected identity",eq(author.selected.full,I.full.identity));
 add("author full member count",author.records.length===12&&receipt.member_count===12);
 for(const k of ["forced_peer","short_peer","six_author"]){
  const o=JSON.parse(get(k)), rs=o.records||o.members;
  for(const r of rs)add(k+" member "+r.path,eq(H.ident(r.body),r.identity));
 }
 const forcePeer=JSON.parse(get("forced_peer")),shortPeer=JSON.parse(get("short_peer")),sixAuth=JSON.parse(get("six_author")),sixReceipt=JSON.parse(get("six_receipt"));
 add("forced exact peer source join",eq(forcePeer.selected.source,I.forced.identity));
 add("forced exact peer public join",eq(forcePeer.selected.public_audit,I.forced_public.identity));
 add("short exact peer source join",eq(shortPeer.selected.source,I.short.identity));
 add("short exact peer public join",eq(shortPeer.selected.public,I.short_public.identity));
 add("new supplier author source join",eq(sixAuth.selected.source,I.six.identity));
 add("new supplier author public join",eq(sixAuth.selected.public,I.six_public.identity));
 add("new supplier receipt carrier join",eq(sixReceipt.complete,I.six_author.identity));
 add("prerequisite remains explicit",author.dependencies.six_peer==="PENDING_AGENT390"&&author.independent_review.prerequisite_status==="ACTIVE");
 const ds=S.scan(get("source")),d=ds.find(x=>x.name==="EightRemainingExitPartition"),t=ds.find(x=>x.name==="remaining_eight_exit_partition");
 add("exact declarations",eq(ds.map(x=>[x.kind,x.name,x.private]),[["def","EightRemainingExitPartition",false],["theorem","remaining_eight_exit_partition",false]]));
 const vars=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f"];
 add("definition sixteen exact parameters",eq(d.args,vars));
 add("theorem seventeen exact parameters",eq(t.args,vars.concat("old")));
 add("theorem exact sole parent premise",norm(t.binders)==="(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (old : EightRemainingUpstreamData L W P J a r u v q h p g b c e f)");
 add("whole old result first",norm(t.type)==="EightRemainingUpstreamData L W P J a r u v q h p g b c e f ∧ EightRemainingExitPartition L W P J a r u v q h p g b c e f");
 add("exact imports",eq([...get("source").matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryActualTenRemainingUpstream","P196.Direct196Nongrowth.TwoEntryTenSeventeenForcedExitEight","P196.Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit"]));
 add("autoImplicit false",/^set_option autoImplicit false$/m.test(get("source")));
 add("async false",/^set_option Elab.async false$/m.test(get("source")));
 add("no unchecked source bypass",!/\b(?:sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*axiom\b/m.test(P.mask(get("source"))));
 add("no new selected actual or return witness",!/\b(?:Canonical|Classical|returnIndex)\b|∃/.test(P.mask(t.body)));
 const ap=JSON.parse(get("api"));
 for(const x of ds){const a=ap.own.find(z=>z.name===x.name);
  for(const k of ["qualified","namespace","kind","arity"])add("own API "+x.name+" "+k,eq(a[k],x[k]));
  for(const k of ["header","binders","type","body"])add("own API "+x.name+" "+k,norm(a[k])===norm(clean(x[k])));
  add("own API "+x.name+" ordered arguments",eq(a.args,x.args));
 }
 for(const a of ap.used){
  const entry=Object.entries(I).find(([,v])=>v.identity.git_blob===a.owner.git_blob), x=entry&&decl(entry[0],a.name);
  add("used API "+a.name+" owner",!!entry&&eq(entry[1].identity,a.owner));
  add("used API "+a.name+" qualified",!!x&&x.qualified===a.qualified);
  for(const k of ["header","binders","type"])add("used API "+a.name+" "+k,!!x&&norm(clean(x[k]))===norm(a[k]));
  add("used API "+a.name+" ordered arguments",!!x&&eq(x.args,a.args));
  if(a.body!==null)add("used API "+a.name+" full definition",!!x&&norm(clean(x.body))===norm(a.body));
 }
 const selectedDefs=[["shared","EightRemainingUpstreamData",9],["forced","SeventeenForcedExitEightData",20],["short","SeventeenEightExitData",15],["six","SeventeenSixExitData",28],["carry","EightSeventeenCarryData",37],["entry","EightFirstExitData",3]];
 const fd={};
 for(const[k,n,count]of selectedDefs){fd[n]=fields(decl(k,n).body);add("projected field count "+n,fd[n].length===count);}
 const old=fd.EightRemainingUpstreamData;
 add("shared first six complete predicates",old.slice(0,6).every((s,i)=>norm(s).startsWith(["EightEntrySystem","GrowingTenJoin","EightAcceptedIncoming","EightFirstExitData","EightSevenSecondIncoming","EightSevenOuterIncoming"][i])));
 add("shared u17 exact OlderData",norm(old[7])==="(u 5 = 17 → EightSeventeenOlderData L W P J a r u v q h p g b c e f)");
 const older=fields(decl("older","EightSeventeenOlderData").body);
 add("older first conjunction gives exact carryData",norm(older[0])==="(EightSeventeenCarryData L W P a r u v q h p g b ∧ EightSeventeenBPorts L a b)");
 add("firstExit exact k alternatives",norm(fd.EightFirstExitData[2])==="∀ k, 1 ≤ k → GrowingCoupledLowExit W P q h p g (3 + k) → (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) → (k = 2 ∧ (u 5 = 16 ∨ u 5 = 18)) ∨ (4 ≤ k ∧ (u 5 = 15 ∨ u 5 = 17))");
 add("forced19 keeps exact k5 and whole before",norm(fd.SeventeenForcedExitEightData[18])==="(∀ k, 1 ≤ k → GrowingCoupledLowExit W P q h p g (3 + k) → (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) → k = 5 ∧ (∀ n, n < 5 → GrowingCoupledNineAt W P q h p g (3 + n)))");
 add("forced20 retains endpoint and interior PostReturn",["FirstGReturn P g (3 + k) returnIndex","FirstGReturn P g 8 returnIndex","returnIndex = W","NextReturnCell P g returnIndex","AdjacentQJoin W P q h p g returnIndex","9 ≤ returnIndex"].every(x=>norm(fd.SeventeenForcedExitEightData[19]).includes(x)));
 add("short8 exact k4/k5 alternatives",norm(fd.SeventeenEightExitData[14]).endsWith("(q 7 = 17 ∧ k = 4) ∨ (q 7 = 18 ∧ k = 5)"));
 add("short6 exact k4/k5 alternatives",norm(fd.SeventeenSixExitData[27]).endsWith("((q 7 = 16 ∨ q 7 = 17) ∧ k = 4) ∨ ((q 7 = 15 ∨ q 7 = 18) ∧ k = 5)"));
 const tail=norm(fd.EightSeventeenCarryData[36]);
 add("six modes retain both q6 values",tail.startsWith("((q 6 = 8 ∧")&&tail.includes("∨ (q 6 = 17 ∧"));
 add("q617 high phase exact correlated bits",tail.endsWith("((a 6 = 6 ∧ carry a 7 = 0 ∧ carry a (L - 6) = 0) ∨ (a 6 = 15 ∧ carry a 7 = 1 ∧ carry a (L - 6) = 1))))"));
 const out=fields(d.body);
 add("four appended outputs",out.length===4);
 const guards=["(u 5 = 15 → SeventeenForcedExitEightData L W P J a r u v q h p g b c e f)","(u 5 = 17 → q 6 = 8 → SeventeenEightExitData W P u v q h p g)","(u 5 = 17 → q 6 = 17 → a 6 = 6 → SeventeenSixExitData L W P J a r u v q h p g b c e f)"];
 guards.forEach((g,i)=>add("complete guarded supplier output "+(i+1),norm(out[i])===g));
 add("long output has only supplied A15 phase",norm(out[3]).endsWith("(6 ≤ k ∧ u 5 = 17 ∧ q 6 = 17 ∧ a 6 = 15 ∧ carry a 7 = 1 ∧ carry a (L - 6) = 1)"));
 const bn=norm(t.body);
 for(const s of ["have kept := old","rcases old with ⟨_system, _joined, _incoming, firstExit, _second, _outer, fifteen, seventeen, _eighteen⟩","same_seventeen_forced_exit_eight L W P J a r u v q h p g b c e f (fifteen hu).2","seventeen_six_short_exit L W P J a r u v q h p g b c e f (seventeen hu)","exact (seventeenExit hu).1.2 hq","exact (seventeenExit hu).2 hq ha","refine ⟨kept, fifteenExit, eightExit, sixExit, ?_⟩","firstExit.2.2 k positive exited before","forced k positive exited before","have carryData := (seventeen hu17).1.1","shortBound k positive exited before","sixBound k positive exited before","⟨later, hu17, q17, highPhase⟩"])add("same-record composition "+s,bn.includes(s));
 add("one forced supplier call",(t.body.match(/\bsame_seventeen_forced_exit_eight\b/g)||[]).length===1);
 add("one short6 supplier call",(t.body.match(/\bseventeen_six_short_exit\b/g)||[]).length===1);
 const dsix=decl("six","seventeen_six_short_exit");
 add("short6 exact input OlderData",norm(dsix.binders)==="(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f)");
 add("short6 retained short8 projection",norm(dsix.type).startsWith("(EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧ (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧"));
 add("short6 exact conditional consequence",norm(dsix.type).endsWith("(q 6 = 17 → a 6 = 6 → SeventeenSixExitData L W P J a r u v q h p g b c e f)"));
 const df=decl("forced","same_seventeen_forced_exit_eight");
 add("forced input consumes whole inherited nested data",norm(old[6]).includes(norm(df.binders.slice(df.binders.indexOf("(old :")+6,-1))));
 const inv=JSON.parse(get("inverse"));let replay=get("draft");
 for(const[sidx,sp]of inv.source_from_preserved_draft.spans.entries()){
  add("inverse forward unique "+sidx,replay.split(sp.before).length===2);
  replay=replay.replace(sp.before,sp.after);
 }
 add("inverse forward exact source",replay===get("source"));
 for(const[sidx,sp]of inv.source_from_preserved_draft.spans.slice().reverse().entries()){
  add("inverse backward unique "+sidx,replay.split(sp.after).length===2);
  replay=replay.replace(sp.after,sp.before);
 }
 add("inverse backward exact original",replay===get("draft"));
 add("inverse four literal spans",inv.source_from_preserved_draft.spans.length===4);
 add("inverse exact public creation",inv.public_creation.body===get("public")&&eq(inv.public_creation.after,I.public.identity));
 add("full audit exact forward",get("full")===inv.full.prepend+get("parent_full")+inv.full.append);
 add("full audit exact parent inverse",get("full").slice(inv.full.prepend.length,get("full").length-inv.full.append.length)===get("parent_full"));
 const strip=s=>s.replace(/^import [^\n]+\n/gm,"");
 add("full exact appended supplier and own recipe",inv.full.append==="\n"+["forced_public","short_public","six_public","public"].map(k=>strip(get(k))).join("\n"));
 add("full only prepends target import",inv.full.prepend==="import P196.Direct196Nongrowth.TwoEntryTenRemainingExitPartition\n");
 const pub=audit("public"),full=audit("full"),oldBlocks=audit("parent_full");
 add("public inventory",eq(inventory("public"),[2,33,1]));
 add("full inventory",eq(inventory("full"),[362,3049,195]));
 add("parent inventory unchanged",eq(inventory("parent_full"),[354,2925,191]));
 const before=oldBlocks,after=full.slice(0,before.length);
 for(let i=0;i<before.length;i++)add("inherited full assertion "+i,["query","binders","type","proof","block"].every(k=>before[i][k]===after[i][k])&&eq(before[i].args,after[i].args));
 const expected=["forced_public","short_public","six_public","public"].flatMap(k=>audit(k));
 for(let i=0;i<expected.length;i++){
  const a=full[before.length+i],b=expected[i];
  add("appended exact assertion "+i,["query","binders","type","proof","block"].every(k=>a[k]===b[k])&&eq(a.args,b.args));
  add("appended namespace scope "+i,b.opens.every(x=>a.opens.includes(x)));
 }
 for(const[k,sourceKey]of[["forced_public","forced"],["short_public","short"],["six_public","six"],["public","source"]]){
  for(const b of audit(k)){
   const x=S.scan(get(sourceKey)).find(d=>d.qualified===b.query);
   add("public source declaration "+b.query,!!x);
   add("public binders "+b.query,!!x&&norm(b.binders)===norm(x.binders));
   add("public ordered args "+b.query,!!x&&eq(b.args,x.args));
   add("public namespace "+b.query,!!x&&b.opens.includes(x.namespace));
   if(x.kind==="def"){
    add("public complete body "+b.query,norm(b.type)===norm(x.qualified+" "+x.args.join(" ")+" ↔ ("+clean(x.body)+")"));
    add("public definitional proof "+b.query,norm(b.proof)==="exact Iff.rfl");
   }else{
    add("public complete type "+b.query,norm(b.type)===norm(x.type));
    add("public exact theorem application "+b.query,norm(b.proof)==="exact "+x.qualified+" "+x.args.join(" "));
   }
  }
 }
 const q=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());
 add("full exact axiom-query order",eq(q(get("full")),["parent_full","forced_public","short_public","six_public","public"].flatMap(k=>q(get(k)))));
 add("full assertion query order",eq(q(get("full")),full.map(b=>b.query)));
 add("own complete body query preserved",pub[0].query===d.qualified&&pub[1].query===t.qualified);
 const authorInputs={};for(const k of Object.keys(JSON.parse(get("author_inputs_manifest")).inputs))authorInputs[k]=I[k];
 const ar=Function(get("author_checker"))()(authorInputs),ab=get("author_checks");
 add("author71 reproduced",ar.passed===71&&ar.comparisons===71&&ar.failed.length===0);
 add("author report byte-exact",JSON.stringify(ar,null,2)+"\n"===ab||JSON.stringify(ar,null,2)===ab||JSON.stringify(ar)+"\n"===ab||JSON.stringify(ar)===ab);
 return{schema:"p196.agent295.remaining-exit-partition.review-checks.v1",status:"SOURCE_API_COMPOSITION_ONLY_UNCOMPILED_PREREQUISITE_PEER_PENDING",comparisons:c.length,passed:c.filter(x=>x.pass).length,failed:c.filter(x=>!x.pass),checks:c,counts:{public:inventory("public"),full:inventory("full")},author_reproduced:{passed:ar.passed,total:ar.comparisons,byte_exact:JSON.stringify(ar)===JSON.stringify(JSON.parse(ab))},execution:{cloud_js:true,lean:false,native:false,host:false,provider_replay:false,ref_mutation:false,enumeration:false}};
};