function reviewBothReversed(H,S,P,I,CText,RText,extra,authorObserved){
 const checks=[],norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const short=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>180?{identity:H.ident(s),form:typeof v==="string"?"TEXT":"JSON"}:v;};
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:short(a),expected:short(b)});
 const yes=(name,v)=>checks.push({name,pass:!!v});
 const count=(s,t)=>s.split(t).length-1;
 const C=JSON.parse(CText),R=JSON.parse(RText),M=Object.fromEntries(C.members.map(m=>[m.key,m]));
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),U=JSON.parse(I.SUPPLY),IM=JSON.parse(M.INPUT_MAP.body);
 const ds=S.scan(I.SOURCE),D=Object.fromEntries(ds.map(d=>[d.name,d])),pubDs=ds.filter(d=>!d.private);
 const pb=P.blocks(I.PUBLIC),fa=P.blocks(I.FULL),pa=P.blocks(I.PARENT_FULL);
 const ns="Direct196Nongrowth.TwoEntryBothReversedNineTransport";
 eq("author complete full identity",H.ident(CText),{bytes:2152726,sha256:"06b8f06b59c703f2cbbad7c4fd22b5ef2fdab425fdde0883aae9a374c7eafe7b",git_blob:"287e85aa231a7f5e59b3b4da309978fe7b6d6cac"});
 eq("author receipt pin",H.ident(RText).git_blob,"7490736faa48b9062e6e853fa80df7faab224de8");
 eq("author member count",C.members.length,15);
 for(const m of C.members)eq("whole author member "+m.key,H.ident(m.body),m.identity);
 eq("input count",Object.keys(I).length,29);
 for(const[k,v]of Object.entries(IM.inputs))eq("exact frozen input "+k,H.ident(I[k]),v.identity);
 for(const k of ["SOURCE","PUBLIC","FULL","API","INVERSE","SUPPLY","ARGUMENT","TOPICS","HISTORY"])eq("embedded current input "+k,M[k].body,I[k]);
 eq("selected source exact",H.ident(I.SOURCE),C.selected.source);
 eq("selected public exact",H.ident(I.PUBLIC),C.selected.public);
 eq("selected full exact",H.ident(I.FULL),C.selected.full);
 eq("source pin",H.ident(I.SOURCE).git_blob,"50fba7a908e579a5cce20056ae4e1c3ae9042171");
 eq("single direct import",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedPHighNineReduction"]);
 eq("only source options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("public declarations",pubDs.map(d=>d.name),["BothReversedLowAt","BothReversedOneFourAt","BothReversedNineAt","BothReversedDepartureAt","both_reversed_one_step","both_reversed_eight_step","BothReversedStepData","BothReversedWalk","BothReversedExitData","both_reversed_step","both_reversed_to_existing_exit","both_reversed_one_to_existing_exit"]);
 eq("public arities",pubDs.map(d=>d.arity),[9,9,9,9,22,22,10,10,10,22,22,22]);
 eq("all selected declarations",ds.length,27);
 eq("private declarations",ds.filter(d=>d.private).length,15);
 const masked=P.mask(I.SOURCE);
 yes("no admitted or native proof",!/\b(?:axiom|sorry|admit|native_decide|unsafe|run_tac|elab)\b/.test(masked));
 yes("no unavailable tactic or minimum",!/\bby_contra\b|\bNat\.find\b/.test(masked));
 yes("no new canonical ancestor or exit selector",!/\bCanonical\b|\borbit\b|previous_columns|canonical_step_digits|FirstGReturn|PostReturn|growing_first_low_exit_by_center/.test(masked));
 yes("no specialized phase identification",!/\bTenCarryPhaseAt\b|\bFlatNineAt\b/.test(masked));
 yes("H12-specific lemmas not reused",!/\bone_zero_zero_zero_small\b|\bfour_growth_lower\b/.test(masked));
 eq("source axiom request inventory",[...I.SOURCE.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),A.source_query_inventory);
 for(const d of ds){
  const a=[...A.public,...A.private].find(x=>x.name===d.name);
  yes("API declaration exists "+d.name,!!a);if(!a)continue;
  for(const k of ["header","binders","type","body","declaration"])eq("independent source/API "+d.name+" "+k,norm(d[k]),norm(a[k]));
  eq("independent args "+d.name,d.args,a.args);eq("independent arity "+d.name,d.arity,a.arity);
  if(!d.private)eq("independent qualification "+d.name,d.qualified,a.qualified);
 }
 const inv=bs=>({queries:bs.length,arguments:bs.reduce((n,b)=>n+b.args.length,0),bodies:bs.filter(b=>/\brfl\b/.test(b.proof)||(/constructor/.test(b.proof)&&/h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(b.proof))).length});
 eq("public exact inventory",inv(pb),{queries:12,arguments:176,bodies:7});
 eq("parent exact inventory",inv(pa),{queries:347,arguments:3114,bodies:195});
 eq("full exact inventory",inv(fa),{queries:359,arguments:3290,bodies:202});
 eq("full query order",fa.map(b=>b.query),A.full_query_inventory);
 for(let i=0;i<pa.length;i++){
  eq("legacy full assertion "+i,fa[i].block,pa[i].block);
  eq("legacy exact binders "+i,fa[i].binders,pa[i].binders);
  eq("legacy result type "+i,fa[i].type,pa[i].type);
  eq("legacy axiom request "+i,fa[i].query,pa[i].query);
 }
 for(let i=0;i<pubDs.length;i++){
  const d=pubDs[i],b=pb[i],f=fa[pa.length+i];
  eq("new public query "+d.name,b.query,d.qualified);
  eq("new full binder "+d.name,norm(b.binders),norm(d.binders));
  eq("new ordered arguments "+d.name,b.args,d.args);
  eq("new complete result/body "+d.name,norm(b.type),norm(d.kind==="def"?`${d.qualified} ${d.args.join(" ")} ↔ (${d.body})`:d.type));
  eq("new complete proof application "+d.name,norm(b.proof),norm(d.kind==="def"?"exact Iff.rfl":`exact ${d.qualified} ${d.args.join(" ")}`));
  eq("full appended assertion "+d.name,f.block,b.block);eq("full appended query "+d.name,f.query,b.query);
  yes("public own namespace visible "+d.name,b.opens.includes(ns));
  yes("full own namespace visible "+d.name,f.opens.includes(ns));
 }
 const cache={};
 for(const k of new Set(A.used_public.map(d=>d.input)))cache[k]=S.scan(I[k]);
 for(const d of A.used_public){
  const o=cache[d.input].find(x=>x.name===d.name);
  yes("imported defining source "+d.name,!!o);if(!o)continue;
  eq("imported owner identity "+d.name,H.ident(I[d.input]),d.source_identity);
  for(const k of ["header","binders","type","body","declaration"])eq("imported exact contract "+d.name+" "+k,norm(o[k]),norm(d[k]));
  eq("imported qualified owner "+d.name,o.qualified,d.qualified);
  eq("imported ordered arguments "+d.name,o.args,d.args);
  const b=fa.find(x=>x.query===d.qualified);
  yes("imported complete audit query "+d.name,!!b);if(!b)continue;
  eq("imported audited binders "+d.name,norm(b.binders),norm(o.binders));
  eq("imported audited arguments "+d.name,b.args,o.args);
  eq("imported full assertion type/body "+d.name,norm(b.type),norm(o.kind==="def"?`${o.qualified} ${o.args.join(" ")} ↔ (${o.body})`:o.type));
  eq("imported full application "+d.name,norm(b.proof).replace(/^exact @/,"exact "),norm(o.kind==="def"?"exact Iff.rfl":`exact ${o.qualified} ${o.args.join(" ")}`));
 }
 for(const d of A.primitive_used){
  yes("literal Foundation defining span "+d.name,I.FOUNDATION.includes(d.declaration));
  eq("Foundation exact identity "+d.name,H.ident(I.FOUNDATION),d.source_identity);
  const b=fa.find(x=>x.query===d.qualified);
  yes("primitive audit request "+d.name,!!b);if(!b)continue;
  eq("primitive audited binders "+d.name,norm(b.binders),norm(d.binders));
  eq("primitive audited arguments "+d.name,b.args,d.args);
  if(d.name!=="carry")eq("primitive type/body "+d.name,norm(b.type),norm(d.kind==="def"?`${d.qualified} ${d.args.join(" ")} ↔ (${d.body})`:d.type));
  else eq("carry exact recursive assertion",norm(b.type),norm("DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)"));
 }
 yes("declared carry owner only",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
 yes("no misplaced audit import",I.FULL.indexOf("\nimport ",I.FULL.indexOf("example"))===-1);
 eq("whole new source creation",V.source_creation.added_body,I.SOURCE);
 eq("created source identity",V.source_creation.after_identity,H.ident(I.SOURCE));
 eq("whole public audit creation",V.public_audit_creation.added_body,I.PUBLIC);
 eq("full audit exact forward",V.full_audit.prefix+I.PARENT_FULL+V.full_audit.suffix,I.FULL);
 eq("full audit exact inverse",I.FULL.slice(V.full_audit.prefix.length,I.FULL.length-V.full_audit.suffix.length),I.PARENT_FULL);
 for(const[k,v]of [["source","PARENT"],["public","PARENT_PUBLIC"],["full","PARENT_FULL"],["API","PARENT_API"]])
  eq("unchanged parent "+k,V.unchanged_parent[k],H.ident(I[v]));
 eq("private donor count",A.copied_private.length,11);
 for(const d of A.copied_private){
  yes("literal selected helper "+d.name,I.SOURCE.includes(d.declaration));
  yes("literal defining helper "+d.name,I[d.input].includes(d.declaration));
  eq("helper exact owner "+d.name,d.owner,H.ident(I[d.input]));
 }

 const prior=cache.PARENT.find(d=>d.name==="reversed_p_high_nine_step");
 const current8="H4NineAt W P q h p g u v i 8 9 9 1 0 1 0";
 const current1="H4NineAt W P q h p g u v i 1 9 9 1 0 1 0";
 const currentOld="H4NineAt W P q h p g u v i 8 14 9 1 0 1 0";
 const ordered=["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","state","exited","before"];
 for(const d of pubDs.filter(d=>d.kind==="theorem"))eq("same22 ordered actual inputs "+d.name,d.args,ordered);
 eq("one-step exact22 frame",D.both_reversed_one_step.binders,prior.binders.replace(currentOld,current1));
 eq("eight-step exact22 frame",D.both_reversed_eight_step.binders,prior.binders.replace(currentOld,current8));
 eq("generic step exact22 frame",D.both_reversed_step.binders,prior.binders.replace(currentOld,"BothReversedNineAt W P q h p g u v i"));
 const oldUniform=cache.P_RESIDUAL.find(d=>d.name==="reversed_p_to_existing_exit");
 eq("uniform exact22 frame",D.both_reversed_to_existing_exit.binders,oldUniform.binders.replaceAll("ReversedPNineAt","BothReversedNineAt"));
 eq("one uniform exact22 frame",D.both_reversed_one_to_existing_exit.binders,D.both_reversed_to_existing_exit.binders.replace("BothReversedNineAt W P q h p g u v i",current1));
 eq("direct import exact module",A.direct_imports[0].module,"P196.Direct196Nongrowth.TwoEntryReversedPHighNineReduction");
 eq("direct source owner identity",A.direct_imports[0].source,H.ident(I.PARENT));
 yes("direct source namespace",I.PARENT.includes("namespace Direct196Nongrowth.TwoEntryReversedPHighNineReduction"));
 eq("original parent pending label",A.direct_imports[0].independent_review,"ROOT_PENDING_AT_CONSTRUCTION");
 eq("carrier original pending label",C.parent.independent_review,"ROOT_PENDING_AT_CONSTRUCTION");
 const pd=JSON.parse(extra.PARENT_PEER_DECISION),pr=JSON.parse(extra.PARENT_PEER_RECEIPT);
 eq("later parent peer exact decision",H.ident(extra.PARENT_PEER_DECISION).git_blob,"c5803422b086b38bcdc17165e0612e01f6cd7111");
 eq("later parent peer exact receipt",H.ident(extra.PARENT_PEER_RECEIPT).git_blob,"27ee4da67c4bb654e95929d3c9755299f1bc2f28");
 eq("later peer source",pd.selected.source,H.ident(I.PARENT));
 eq("later peer full audit",pd.selected.full,H.ident(I.PARENT_FULL));
 eq("later peer API",pd.selected.API,H.ident(I.PARENT_API));
 eq("later peer source-only",pd.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("later receipt decision",pr.decision,H.ident(extra.PARENT_PEER_DECISION));
 eq("later receipt complete",pr.complete.git_blob,"94aaa45765e49d94c96e858f6074d3b4807f873b");
 const delta=V.eight_proof_delta;
 eq("eight adapter before full declaration",delta.before,prior.declaration);
 eq("eight adapter after full declaration",delta.after,D.both_reversed_eight_step.declaration);
 eq("eight adapter exact owner",delta.owner,H.ident(I.PARENT));
 let forward=delta.before;
 for(const[e,d]of delta.edits.entries()){
  eq("eight adapter forward count "+e,count(forward,d.before),d.count);
  forward=forward.split(d.before).join(d.after);
 }
 eq("eight adapter exact forward",forward,delta.after);
 let reverse=delta.after;
 for(const[e,d]of [...delta.edits].reverse().entries()){
  eq("eight adapter reverse count "+e,count(reverse,d.after),d.count);
  reverse=reverse.split(d.after).join(d.before);
 }
 eq("eight adapter exact reverse",reverse,delta.before);
 eq("old currentH14 unused count",count(prior.body,"_h14"),1);
 eq("new currentH9 unused count",count(D.both_reversed_eight_step.body,"_h9"),1);
 eq("API eight adapter equals inverse",A.public_proof_adapters.eight,delta);
 const td=V.transport_delta;
 eq("transport actual owner",td.owner,H.ident(I.P_RESIDUAL));
 const substitutions=(s,edits)=>edits.reduce((t,e)=>t.split(e.before).join(e.after),s);
 for(const [i,d]of td.definitions.entries()){
  yes("transport defining donor "+i,I.P_RESIDUAL.includes(d.before));
  yes("transport complete current definition "+i,I.SOURCE.includes(d.after));
  eq("transport exact forward "+i,substitutions(d.before,d.substitutions),d.after);
  eq("transport exact inverse "+i,substitutions(d.after,[...d.substitutions].reverse().map(e=>({before:e.after,after:e.before}))),d.before);
 }
 eq("uniform donor exact declaration",td.induction.before,oldUniform.declaration);
 eq("uniform current exact declaration",td.induction.after,D.both_reversed_to_existing_exit.declaration);
 eq("uniform exact name substitution",substitutions(td.induction.before,td.induction.substitutions),td.induction.after);
 eq("uniform exact reverse substitution",substitutions(td.induction.after,[...td.induction.substitutions].reverse().map(e=>({before:e.after,after:e.before}))),td.induction.before);
 eq("API transport adapter equals inverse",A.public_proof_adapters.transport,td);
 const draft=V.preselection_explicit_construction;
 let earlier=I.SOURCE;
 for(const[e,d]of [...draft.edits].reverse().entries()){
  eq("preselection reverse unique span "+e,count(earlier,d.after),1);
  earlier=earlier.replace(d.after,d.before);
 }
 eq("preselection computed-only identity",H.ident(earlier),draft.before_identity);
 let selected=earlier;
 for(const[e,d]of draft.edits.entries()){
  eq("preselection forward unique span "+e,count(selected,d.before),1);
  selected=selected.replace(d.before,d.after);
 }
 eq("preselection exact selected reconstruction",selected,I.SOURCE);
 eq("preselection explicitly unpublished",draft.before_status,"COMPUTED_DRAFT_NOT_PUBLISHED");
 eq("preselection selected identity",draft.after_identity,H.ident(I.SOURCE));
 const history=JSON.parse(I.HISTORY);
 eq("preserved observer kinds",history.observations.map(d=>d.kind),["DATA_READER_LOOKUP_ERROR","TOOL_CALL_ABORTED_BEFORE_DISPATCH"]);
 eq("history preselection exact",history.preselection_construction,draft);
 eq("selected post-publication edits",history.selected_source_edits_after_publication,0);
 const local=(n,s,label)=>yes("source evidence "+label,norm(D[n].declaration).includes(norm(s)));
 local("Cell","lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧ y + 10 * (lo + h) = 2 * x + l + bi","NG complete quotients");
 local("GCell","lo = (x + l) / 10 ∧ b = (x + bi) / 10 ∧ y + 10 * (lo + outer) = x + previous + l + b","actual growing outer term");
 local("actual_growing_eq","L - i + 1 = L - (i - 1)","true shifted outer index");
 for(const s of ["true_uv_at W u v q i hu hv cu cv uv vq room","rw [qh i (by omega)] at qc","rw [hp i (by omega)] at hc","rw [pg i (by omega)] at pc"])local("physical_cells",s,s);
 yes("room before next maps",D.next_at.body.indexOf("have nextRoom : i + 1 < W")<D.next_at.body.indexOf("physical_cells W P"));
 for(const s of ["have g9 : g i = 9 := band.1.1.1","have exitSmall : g j ≤ 4 := exited.1.1.1","nine_band_step P g i ag gend guard","(before (i + 1) (by omega) (by omega)).1.1.1","by simpa only [same] using exited"])local("next_at",s,s);
 local("one_zero_one_zero_guarded","(hc : Cell h p 1 0 hl hb) (pc : Cell p g 1 0 pl pb) (domain : g = 9 ∨ g ≤ 4)","exact scalar premises");
 for(const s of ["have hUpper : h ≤ 9","have pUpper : p ≤ 9","by_cases h9 : h = 9","have hl0 : hl = 0","by_cases p9 : p = 9","have pl0 : pl = 0","rcases domain with nine | low"])local("one_zero_one_zero_guarded",s,s);
 for(const s of [
 "h = 0 ∧ p = 1 ∧ 3 ≤ g ∧ g ≤ 4 ∧ hl = 0 ∧ hb = 0 ∧ pl = 0 ∧ g = 3 + pb",
 "h = 1 ∧ p = 4 ∧ g = 9 ∧ hl = 0 ∧ hb = 1 ∧ pl = 0 ∧ pb = 0",
 "h = 4 ∧ p = 9 ∧ g = 9 ∧ hl = 0 ∧ hb = 0 ∧ pl = 1 ∧ pb = 0",
 "h = 9 ∧ p = 9 ∧ g = 9 ∧ hl = 1 ∧ hb = 0 ∧ pl = 1 ∧ pb = 0"
 ])local("one_zero_one_zero_guarded",s,"complete correlated HP profile "+s);
 for(const n of ["one_growth_zero","one_growth_one","one_growth_regular"]){
  local(n,"previous + l = 1 + 10 * outer",n+" exact packed-one");
  local(n,"rcases parts with small | boundary | high",n+" retains Q9 case");
 }
 eq("exact low Q9 correlated conclusion",norm(D.one_growth_zero.type),norm("previous = 10 ∧ l = 1 ∧ outer = 1 ∧ x = 9 ∧ lo = 1 ∧ b = 0 ∧ bi = 0"));
 eq("exact H1 two aliases",norm(D.one_growth_one.type),norm("(x = 0 ∧ lo = 0 ∧ b = 0) ∨ (previous = 10 ∧ l = 1 ∧ outer = 1 ∧ x = 9 ∧ lo = 1 ∧ b = 1 ∧ bi = 1)"));
 eq("regular genuine floor cuts",norm(D.one_growth_regular.type),norm("lo = x / 10 ∧ b = x / 10 ∧ x + 1 = h + 9 * (x / 10)"));
 local("one_growth_regular","(lower : 4 ≤ h) (upper : h ≤ 9)","range imposed only for regular H4/H9");
 local("one_growth_regular","rcases phase with one | ten <;> omega","regular Q9 excluded before floor conclusion");
 const one=D.both_reversed_one_step.body;
 yes("whole one-state first",/^by\s+refine ⟨state, \?_⟩/.test(one));
 yes("whole eight-state first",/^by\s+refine ⟨state, \?_⟩/.test(D.both_reversed_eight_step.body));
 eq("one existing next map adapter",count(one,"next_at W P"),1);
 local("both_reversed_one_step","ctx hu hv cu cv uv vq limit room state.1 exited before","same22 physical next call");
 local("both_reversed_one_step","q i = 1 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0","oldQ1 ports");
 local("both_reversed_one_step","q i = 10 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1","oldQ10 ports");
 local("both_reversed_one_step","rw [hl, hb] at hc","actual H1/0 inlet");
 local("both_reversed_one_step","rw [pl, pb] at pc","actual P1/0 inlet");
 local("both_reversed_one_step","have retained := cells","whole UV and physical cells retained");
 local("both_reversed_one_step","rcases profiles with low | one | four | nine","all four physical HP profiles");
 const lowSegment=one.slice(one.indexOf("· rcases low"),one.indexOf("· rcases one"));
 const aliasSegment=one.slice(one.indexOf("· rcases one"),one.indexOf("· rcases four"));
 yes("low alias uses exact zero helper",lowSegment.includes("one_growth_zero"));
 yes("low alias not regular floor helper",!lowSegment.includes("one_growth_regular"));
 yes("H1 alias uses exact one helper",aliasSegment.includes("one_growth_one"));
 yes("H1 alias not regular floor helper",!aliasSegment.includes("one_growth_regular"));
 eq("regular helper exactly two branches",count(one,":= one_growth_regular"),2);
 eq("same original low call exactly once",count(one,":= lowAt gUpper"),1);
 eq("same strict nine calls",count(one,":= nineAt g9"),3);
 local("both_reversed_one_step","q (i + 1) = 3 ∨ q (i + 1) = 12","regular H4 Q pair");
 local("both_reversed_one_step","q (i + 1) = 8 ∨ q (i + 1) = 17","regular H9 Q pair");
 for(const s of [
 "GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i",
 "carry h i = 1 ∧ carry h (P - i) = 0",
 "carry p i = 1 ∧ carry p (P - i) = 0",
 "h i = 0 ∧ p i = 1 ∧ 3 ≤ g i ∧ g i ≤ 4",
 "carry h (i + 1) = 0 ∧ carry h (P - (i + 1)) = 0",
 "carry p (i + 1) = 0 ∧ g i = 3 + carry p (P - (i + 1))",
 "q i = 9 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 0",
 "carry q (W - (i + 1)) = 0 ∧ q (i - 1) = 10",
 "carry q i = 1 ∧ carry q (W - (i - 1)) = 1"
 ])local("BothReversedLowAt",s,"full low port "+s);
 for(const s of [
 "GrowingCoupledNineAt W P q h p g i ∧ H4CellsAt W P q h p g u v i",
 "h i = 1 ∧ p i = 4",
 "carry h (i + 1) = 0 ∧ carry h (P - (i + 1)) = 1",
 "carry p (i + 1) = 0 ∧ carry p (P - (i + 1)) = 0",
 "q i = 0 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0",
 "q i = 9 ∧ q (i - 1) = 10 ∧ carry q i = 1",
 "carry q (W - (i - 1)) = 1 ∧ carry q (i + 1) = 1",
 "carry q (W - i) = 1 ∧ carry q (W - (i + 1)) = 1"
 ])local("BothReversedOneFourAt",s,"full H1/P4 port "+s);
 for(const n of ["BothReversedLowAt","BothReversedOneFourAt"])yes("no Q9 false floor in "+n,!D[n].body.includes("/ 10"));
 eq("exact two regular phases",norm(D.BothReversedNineAt.body),norm("H4NineAt W P q h p g u v i 1 9 9 1 0 1 0 ∨ H4NineAt W P q h p g u v i 8 9 9 1 0 1 0"));
 eq("exact two departures",norm(D.BothReversedDepartureAt.body),norm("BothReversedOneFourAt W P q h p g u v i ∨ H4NineAt W P q h p g u v i 3 4 9 0 0 1 0"));
 yes("whole generic step input first",norm(D.BothReversedStepData.body).startsWith(norm("BothReversedNineAt W P q h p g u v i ∧")));
 local("BothReversedStepData","H4NineAt W P q h p g u v i 1 9 9 1 0 1 0 ∧ H4NineAt W P q h p g u v (i + 1) 8 9 9 1 0 1 0","one-to-eight exact toggle");
 local("BothReversedStepData","H4NineAt W P q h p g u v i 8 9 9 1 0 1 0 ∧ H4NineAt W P q h p g u v (i + 1) 1 9 9 1 0 1 0","eight-to-one exact toggle");
 local("BothReversedWalk","∀ t, t < count → BothReversedNineAt W P q h p g u v (i + t)","full walk every phase position");
 for(const s of [
 "GrowingCoupledLowExit W P q h p g j",
 "∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s",
 "∃ count, 0 < count ∧ i + count ≤ j",
 "BothReversedWalk W P q h p g u v i count",
 "BothReversedStepData W P q h p g u v (i + count - 1) j",
 "i + count = j ∧ BothReversedLowAt W P q h p g u v (i + count)",
 "i + count < j ∧ BothReversedDepartureAt W P q h p g u v (i + count)"
 ])local("BothReversedExitData",s,"complete same-j exit field "+s);
 const uniform=D.both_reversed_to_existing_exit.body;
 for(const s of [
 "∀ fuel start, start + fuel = j",
 "induction fuel with",
 "have same : start = j",
 "have low : g j ≤ 4 := exited.1.1.1",
 "ctx hu hv cu cv uv vq (by omega) room current exited beforeStart",
 "ih (start + 1) (by omega) nextState beforeNext",
 "start + (count + 1) = (start + 1) + count",
 "start + (count + 1) - 1 = (start + 1) + count - 1",
 "have older := walk (t - 1) (by omega)",
 "(start + 1) + (t - 1) = start + t",
 "refine ⟨state, exited, before, ?_⟩",
 "exact seek (j - i) i (by omega) state before"
 ])local("both_reversed_to_existing_exit",s,"actual distance induction "+s);
 eq("both terminal immediate counts retained",count(uniform,"refine ⟨1, by decide, by omega, ?_, ?_, ?_⟩"),2);
 local("both_reversed_one_to_existing_exit","ctx hu hv cu cv uv vq limit room (Or.inl state) exited before","same initial phase specialization");
 local("both_reversed_one_to_existing_exit","exact ⟨state, retained.2⟩","original one-phase retained first");
 const supply=U;
 eq("supply public contract count",supply.public_arguments.length,A.public.length);
 for(const x of supply.public_arguments){
  const d=D[x.name];yes("supply declaration "+x.name,!!d);if(!d)continue;
  for(const key of ["binders","args","arity","type"])eq("supply complete "+x.name+" "+key,x[key],d[key]);
 }
 eq("supply public full predicate count",supply.new_predicate_fields.length,7);
 for(const f of supply.new_predicate_fields){
  eq("supply full definition binder "+f.name,norm(f.binders),norm(D[f.name].binders));
  eq("supply full definition body "+f.name,norm(f.body),norm(D[f.name].body));
 }
 eq("author report exact reproduction",authorObserved,M.REPORT.body);
 const ar=JSON.parse(authorObserved);eq("author1882 reproduced",[ar.passed,ar.total],[1882,1882]);eq("author failures",ar.failed,[]);
 for(const[k,v]of Object.entries(A.execution))eq("source-only execution "+k,v,0);
 eq("author topic count",JSON.parse(I.TOPICS).count,40);
 return{schema:"p196.295.both-reversed.independent-checks.v1",scope:"SOURCE_DATA_ONLY_NOT_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}
