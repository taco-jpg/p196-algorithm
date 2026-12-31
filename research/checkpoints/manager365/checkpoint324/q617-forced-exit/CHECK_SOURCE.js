return function(inputs,H,P,A,F){
 const tests=[];const add=(name,pass,detail)=>tests.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const dsOf=s=>P.scan(s).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 for(const[name,v]of Object.entries(inputs))add("whole identity "+name,same(H.ident(v.body),v.identity));
 const src=inputs.source.body,ds=dsOf(src),own=ds.filter(d=>!d.private),parent=dsOf(inputs.parentSource.body),guarded=dsOf(inputs.guardedOwner.body);
 const pub=A(inputs.publicAudit.body,P),full=A(inputs.fullAudit.body,P),base=A(inputs.parentFull.body,P);
 const api=JSON.parse(inputs.api.body),inv=JSON.parse(inputs.inverse.body),supply=JSON.parse(inputs.supply.body),peer=JSON.parse(inputs.parentPeer.body);
 const theorem=ds.find(d=>d.name==="same_seventeen_forced_exit_eight"),data=ds.find(d=>d.name==="SeventeenForcedExitEightData"),prior=parent.find(d=>d.name==="same_seventeen_outer_eight");
 add("status source only",src.includes("SOURCE_ONLY_UNCOMPILED"));
 add("exact two imports",same([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenIncomingEight","P196.Direct196Nongrowth.TwoEntryPostReturnCarryCore"]));
 add("autoImplicit false",src.includes("set_option autoImplicit false"));
 add("async false",src.includes("set_option Elab.async false"));
 add("no proof placeholder",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b)/.test(src));
 add("no reserved prefix binder",!/(?:have|let|\()\s+prefix\s*:/.test(src));
 add("eleven source declarations",ds.length===11);
 add("public2 arguments33",own.length===2&&own.reduce((n,d)=>n+d.args.length,0)===33);
 add("same17 caller names",same(theorem.args,prior.args));
 add("whole old binder exact",theorem.binders.includes("(old : "+prior.type+")"));
 add("whole old conclusion first",theorem.type==="("+prior.type+") ∧\n    SeventeenForcedExitEightData L W P J a r u v q h p g b c e f");
 add("old actual result not replaced",src.includes("have kept := old")&&src.includes("exact ⟨kept, fifteen, pl7"));
 add("no new ordinary p7 premise",theorem.args.length===17&&!theorem.binders.includes("(pl7"));
 add("no new age or room premise",theorem.args.at(-1)==="old"&&!theorem.binders.includes("(room")&&!theorem.binders.includes("(age"));
 for(const d of ds){
  const a=api.own.find(x=>x.name===d.name);
  add("API header "+d.name,a?.header===d.header);
  add("API binder order "+d.name,same(a?.args,d.args));
  add("API complete type "+d.name,a?.type===d.type);
  if(d.kind==="def")add("API full body "+d.name,a?.body===d.body);
 }
 for(const name of ["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell","mapped_flat_cell","mapped_growing_cell"]){
  const d=ds.find(x=>x.name===name),p=parent.find(x=>x.name===name),a=api.literal_helper_reuse.find(x=>x.name===name);
  add("literal same helper "+name,d.declaration===p.declaration);
  add("helper exact owner "+name,same(a.source,inputs.parentSource.identity));
  add("helper declaration fingerprint "+name,same(a.declaration,H.ident(d.declaration)));
 }
 const hp=ds.find(d=>d.name==="initial_hp_ports"),hp0=guarded.find(d=>d.name==="initial_hp_ports");
 add("initial hp complete literal proof",hp.declaration===hp0.declaration);
 add("initial hp full14 parameters",hp.args.length===14);
 add("initial hp owner exact",same(api.literal_helper_reuse.find(x=>x.name==="initial_hp_ports").source,inputs.guardedOwner.identity));
 for(const m of api.imported_owners){
  const v=inputs[m.label],d=dsOf(v.body).find(x=>x.name===m.name),a=base.find(x=>x.query===d.qualified);
  add("import source identity "+m.name,same(m.source,v.identity));
  add("import complete header "+m.name,m.header===d.header);
  add("import binder order "+m.name,same(m.args,d.args));
  add("import full result "+m.name,m.type===d.type);
  add("inherited imported binder audit "+m.name,norm(a.binders)===norm(d.binders));
  add("inherited imported result audit "+m.name,norm(a.type)===norm(d.type));
 }
 add("public2/33/1",pub.length===2&&pub.reduce((n,a)=>n+a.args.length,0)===33&&pub.filter(a=>/\brfl\b/.test(a.proof)).length===1);
 add("full283/2247/155",full.length===283&&full.reduce((n,a)=>n+a.args.length,0)===2247&&full.filter(a=>/\brfl\b/.test(a.proof)||a.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length===155);
 add("full query count283",(inputs.fullAudit.body.match(/^#print axioms /gm)||[]).length===283);
 for(let i=0;i<pub.length;i++){
  const a=pub[i],d=own[i];
  add("own exact binder order "+d.name,same(a.args,d.args));
  add("own complete binder text "+d.name,norm(a.binders)===norm(d.binders));
  add("own query exact "+d.name,a.query===d.qualified);
  add("own namespace before example "+d.name,a.opens.includes(d.namespace));
  add("own full contract "+d.name,norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  add("own proof exact "+d.name,a.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  add("own full section exact "+d.name,full[base.length+i].block===a.block&&full[base.length+i].query===a.query);
 }
 add("281 original contracts",base.length===281);
 for(let i=0;i<base.length;i++)add("parent full contract unchanged "+i+" "+base[i].query,base[i].block===full[i].block&&base[i].query===full[i].query);
 add("canonical carry owner retained",inputs.fullAudit.body.includes("#print axioms DecimalDigits.carry")&&!inputs.fullAudit.body.includes("FoldedDecimal.carry"));
 let fw=inputs.checkpoint.body;
 for(const s of inv.checkpoint_to_source.spans){add("unique source before span "+s.before.slice(0,80),fw.split(s.before).length===2);fw=fw.replace(s.before,s.after);}
 add("checkpoint forward exact",fw===src);
 let bk=src;for(const s of [...inv.checkpoint_to_source.spans].reverse()){add("unique source after span "+s.after.slice(0,80),bk.split(s.after).length===2);bk=bk.replace(s.after,s.before);}
 add("checkpoint inverse exact",bk===inputs.checkpoint.body);
 add("checkpoint binding exact",same(inv.checkpoint_to_source.before,inputs.checkpoint.identity)&&same(inv.checkpoint_to_source.after,inputs.source.identity));
 add("audit creation exact",inv.public_audit.before===null&&inv.public_audit.body===inputs.publicAudit.body&&same(inv.public_audit.after,inputs.publicAudit.identity));
 const pre=inv.full_audit.prepend,post=inv.full_audit.append;
 add("full audit forward exact",pre+inputs.parentFull.body+post===inputs.fullAudit.body);
 add("full audit inverse exact",inputs.fullAudit.body.startsWith(pre)&&inputs.fullAudit.body.endsWith(post)&&inputs.fullAudit.body.slice(pre.length,-post.length)===inputs.parentFull.body);
 add("full audit exact before/after pins",same(inv.full_audit.before,inputs.parentFull.identity)&&same(inv.full_audit.after,inputs.fullAudit.identity));
 const postOwner=dsOf(inputs.Q617EXIT_POST_OWNER.body).find(d=>d.name==="same_post_return");
 const oldPost=postOwner.type.replace(/\br\b/g,"returnIndex").replace(/\bj\b/g,"(3 + k)");
 const normalized=postOwner.type.replace(/\br\b/g,"returnIndex").replace(/\bj\b/g,"8");
 add("full PostReturn owner type exact",api.full_post_return.original_type===postOwner.type);
 add("full supplied PostReturn exact",api.full_post_return.supplied_type===oldPost&&data.body.includes("("+oldPost+")"));
 add("full normalized PostReturn exact",api.full_post_return.normalized_type===normalized&&data.body.includes("("+normalized+")"));
 add("full PostReturn transported, not recomputed",src.includes("simpa only [index] using post")&&!/\bsame_post_return\b/.test(P.mask(src)));
 add("same returnIndex retained",src.includes("have later := samePost.1.1")&&src.includes("exact ⟨selected, samePost, by omega⟩"));
 add("no replacement return witness",!src.includes("obtain ⟨returnIndex")&&!src.includes("choose returnIndex"));
 const allowed=new Set([...data.args,"k","n","returnIndex","carry","GrowingCoupledLowExit","GrowingCoupledNineAt","FirstGReturn","FirstReturnColumn","NextReturnCell","UpperNineAt","EighteenNinePFamily","AdjacentQJoin","AllIncomingBalance","nextColumns"]);
 const toks=[...data.body.matchAll(/\b[A-Za-z_][A-Za-z0-9_]*\b/g)].map(m=>m[0]);
 add("complete public bound-identifier inventory",toks.every(t=>allowed.has(t)),[...new Set(toks.filter(t=>!allowed.has(t)))]);
 for(const n of data.args)add("predicate parameter used "+n,new RegExp("\\b"+n+"\\b").test(data.body));
 add("twenty full data fields",F(data.body).length===20);
 add("API twenty-field body exact",same(api.new_data_fields,F(data.body)));
 const fieldChecks=[
 ["Q617EXIT_FIFTEEN_OWNER","EightEntrySystem",16],
 ["Q617EXIT_FIFTEEN_OWNER","EightEntryPorts",24],
 ["guardedOwner","EightFifteenSeventeenPorts",28]
 ];
 for(const[label,name,count]of fieldChecks)add("full destructure owner count "+name,F(dsOf(inputs[label].body).find(d=>d.name===name).body).length===count);
 const snippets=[
 "have system := old.1.1.1.1","have joined := old.1.1.1.2.1","have incoming := old.1.1.1.2.2.1","have ports := old.1.1.1.2.2.2",
 "have r57 : r 5 = 7 := by omega","have rb6bit := cbr (W - 6) (by omega)","have fifteen : u 5 = 15 := by omega",
 "eight_entry_fifteen_open L W P a r u v q h p g systemKept fifteen",
 "initial_hp_ports P h p g coupled (by omega) h0 h1 h2 h3 h4 p3 p4 g4",
 "rw [p59, pl5] <;> decide","rw [p69, pl6] <;> decide",
 "have u8ports : carry u 8 = 0 ∧ carry u (W - 8) = 1",
 "have v8ports : carry v 8 = 0 ∧ carry v (W - 8) = 0",
 "have q8ports : carry q 8 = 1 ∧ carry q (W - 7) = 1",
 "have h8ports : carry h 8 = 1 ∧ carry h (P - 8) = 0",
 "have p8ports : carry p 8 = 1 ∧ carry p (P - 8) = 1",
 "nine_band_step P g 7 ag endG guard (by omega) full7.1.1",
 "GCell a 9 r 0 1 al 1 ab","Cell r u 1 0 rl rb","Cell u v 0 1 ul ub","Cell v q 0 0 vl vb",
 "GCell q 18 h 1 1 ql qb qi","Cell h p 1 0 hl hb","Cell p g 1 1 pl pb","(guardUpper : g ≤ 9)",
 "have hLower : 8 ≤ h := by omega","have hUpper : h ≤ 9 := by omega","have hNine : h = 9 := by omega",
 "have qCases : q = 0 ∨ q = 9",
 "mapped_growing_cell L W a r 8","mapped_flat_cell W r u 8","mapped_flat_cell W u v 8",
 "mapped_flat_cell W v q 8","mapped_growing_cell W P q h 8","mapped_flat_cell P h p 8","mapped_flat_cell P p g 8",
 "rw [a79, al8, ab7, ab8] at ac8","rw [q718, q8ports.1, q8ports.2] at qc8",
 "low_exit_coupled P h p g 8 coupled","growing_low_exit W P q h p g 8 ctx",
 "have lower := oldExitBound k positive exited before","have atEight := before 5 (by omega)",
 "change g 8 = 9 at value","exact ⟨selected, by intro n hn; exact before n (by omega)⟩",
 "have index : 3 + k = 8 := by omega"
 ];
 for(const s of snippets)add("exact SAME proof join "+s,src.includes(s));
 add("first exit equality is a conclusion",data.body.includes("k = 5 ∧ (∀ n, n < 5")&&!theorem.binders.includes("k = 5"));
 add("two correlated A8/Q8 modes retained",data.body.includes("a 8 = 14")&&data.body.includes("q 8 = 0")&&data.body.includes("a 8 = 15")&&data.body.includes("q 8 = 9"));
 add("second-family E2 reflected bit explicit",data.body.includes("f 8 = 4 + 9 * carry f (J - 8)"));
 add("older carry complement retained",data.body.includes("carry b (L - 9) + carry c (L - 9) = 1"));
 add("no next-column classifier added",!src.includes("theorem cell_nine")&&!src.includes("theorem ninth"));
 add("parent peer exact source binding",same(peer.selected.eight_source,inputs.parentSource.identity));
 add("parent peer exact full audit binding",same(peer.selected.eight_full_audit,inputs.parentFull.identity));
 add("parent peer source-only status",peer.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED"&&peer.concrete_candidate_defects.length===0);
 add("parent peer1971 checks",peer.independent_checks.executed===1971&&peer.independent_checks.passed===1971);
 add("actual merge ownership retained",supply.actual_integration.owner==="Root"&&supply.actual_integration.new_actual_wrapper===false&&supply.actual_integration.additional_original9_input===false);
 add("no caller first-return premise",theorem.args.at(-1)==="old"&&!theorem.binders.includes("returnIndex"));
 const topics=[
 "Whole previous cell8 result is returned first, with exactly the same17 named caller binders.",
 "A5=16 and the existing unconditional A5=R5+9 relation give R5=7 without a circular U5 assumption.",
 "The System U5 equation, U5≥15 and the genuine carry bound derive U5=15.",
 "Existing fifteen supplier gives P5=P6=9 on the same rows; no classifier is re-proved.",
 "Literal initial_hp_ports has every original H/P/G premise, and derives P ordinary5=0.",
 "Two guarded ordinary recurrences derive P ordinary7=0 internally.",
 "Cell7 U/V maps yield the true0/1 and0/0 inlet pairs at8.",
 "Cell7 Q=18 yields ordinary Q8=1 and reflected previous Q7=1.",
 "Cell7 H17→P14 forces the true H1/0 inlet at8.",
 "Cell7 P14→G9 with derived P ordinary7=0 forces the true P1/1 inlet at8.",
 "The complete SourceGuard is used by the existing nine_band_step; its exhaustive alternative gives G8≤9.",
 "Seven SAME cell8 maps preserve all outgoing and next-reflected carries.",
 "H8 is8 or9; H8=8 would force G8≥15 and is excluded by the guard consequence.",
 "H8=P8=9 and G8=0 are the unsynchronized zero low exit, not NineBandAt8.",
 "Q8=0/9 remains correlated with A/R/U/V8 and its own true carry alternatives.",
 "Both older B7 families are narrowed through exact linear equations, without independent carry enumeration.",
 "The second-family E2 reflected cut8 remains explicit and unfixed.",
 "The existing guarded supplier rules out first-exit offsets below5.",
 "The SAME before-run clause at n=5 rules out offsets above5 because G8=0.",
 "The supplied before-run states for every n<5 are retained explicitly.",
 "The complete PostReturn record is equality-transported to exit8 with the same returnIndex and every endpoint branch.",
 "No exact later return position, whole-arm exclusion or orbit realization is claimed.",
 "No new Actual wrapper, age, room, canonical witness, graph expansion or native action is introduced.",
 "Executed JS source/DATA checks are distinct from Lean elaboration and independent peer acceptance."
 ];
 return{schema:"p196-q617-forced-exit-eight-source-data-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",checked:tests.length,passed:tests.filter(t=>t.pass).length,failed:tests.filter(t=>!t.pass),tests,manual_topics:topics,manual_topic_count:topics.length,selected:{source:inputs.source.identity,public_audit:inputs.publicAudit.identity,full_audit:inputs.fullAudit.identity},execution:{javascript_source_data:true,lean_elaboration:false,native:0,host:0,provider_replay:0,arithmetic_enumeration:0,ref:0,budget_action:0}};
};