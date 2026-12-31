function reviewH11(H,S,P,I,CText,RText,extra,authorObserved){
 const checks=[],norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const short=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>180?{identity:H.ident(s),form:typeof v==="string"?"TEXT":"JSON"}:v;};
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:short(a),expected:short(b)});
 const yes=(name,v)=>checks.push({name,pass:!!v});
 const count=(s,t)=>s.split(t).length-1;
 const C=JSON.parse(CText),R=JSON.parse(RText),M=Object.fromEntries(C.members.map(m=>[m.key,m]));
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),U=JSON.parse(I.SUPPLY),IM=JSON.parse(M.INPUT_MAP.body);
 const ds=S.scan(I.SOURCE),D=Object.fromEntries(ds.map(d=>[d.name,d])),pubDs=ds.filter(d=>!d.private);
 const pb=P.blocks(I.PUBLIC),fa=P.blocks(I.FULL),pa=P.blocks(I.PARENT_FULL);
 const ns="Direct196Nongrowth.TwoEntryH11RejoinTransport";
 eq("author complete full identity",H.ident(CText),{bytes:2049561,sha256:"95efde4cd5d93926043b8c82f9a79c2c322b848b995742add8977b69616aab15",git_blob:"a632c199fcde4084413c3e0a3b20655dbe4fbb06"});
 eq("author receipt pin",H.ident(RText).git_blob,"cbcbce06a748388e0c16e348323275cd2263eb5b");
 eq("author member count",C.members.length,17);
 for(const m of C.members)eq("whole author member "+m.key,H.ident(m.body),m.identity);
 eq("input count",Object.keys(I).length,30);
 for(const[k,v]of Object.entries(IM.inputs))eq("exact frozen input "+k,H.ident(I[k]),v.identity);
 for(const k of ["SOURCE","PUBLIC","FULL","API","INVERSE","SUPPLY","ARGUMENT","TOPICS","HISTORY"])eq("embedded current input "+k,M[k].body,I[k]);
 eq("selected source exact",H.ident(I.SOURCE),C.selected.source);
 eq("selected public exact",H.ident(I.PUBLIC),C.selected.public);
 eq("selected full exact",H.ident(I.FULL),C.selected.full);
 eq("source pin",H.ident(I.SOURCE).git_blob,"fa735302cd3b255fd68294880a26f971cc6b315a");
 eq("single direct import",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedPDepartureTransport"]);
 eq("only source options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("public declarations",pubDs.map(d=>d.name),["H11FirstLowAt","H11SecondLowAt","h11_first_step","h11_second_step","H11RejoinData","h11_rejoin_to_existing_exit"]);
 eq("public arities",pubDs.map(d=>d.arity),[9,9,22,22,10,22]);
 eq("all selected declarations",ds.length,23);
 eq("private declarations",ds.filter(d=>d.private).length,17);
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
 eq("public exact inventory",inv(pb),{queries:6,arguments:94,bodies:3});
 eq("parent exact inventory",inv(pa),{queries:346,arguments:3092,bodies:195});
 eq("full exact inventory",inv(fa),{queries:352,arguments:3186,bodies:198});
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
 eq("private donor count",A.copied_private.length,9);
 for(const d of A.copied_private){
  yes("literal selected helper "+d.name,I.SOURCE.includes(d.declaration));
  yes("literal defining helper "+d.name,I[d.input].includes(d.declaration));
  eq("helper exact owner "+d.name,d.owner,H.ident(I[d.input]));
 }

 const parentDs=S.scan(I.PARENT),parentStep=parentDs.find(d=>d.name==="reversed_p_departure_step");
 const current="H4NineAt W P q h p g u v i 5 11 4 1 1 0 0";
 const middle="H4NineAt W P q h p g u v i 6 11 4 1 1 0 1";
 for(const[n,state]of [["h11_first_step",current],["h11_second_step",middle],["h11_rejoin_to_existing_exit",current]]){
  eq("literal22 original frame "+n,D[n].binders,parentStep.binders.replace("ReversedPDepartureAt W P q h p g u v i",state));
  eq("literal22 ordered supplied arguments "+n,D[n].args,parentStep.args);
 }
 eq("direct module owner",A.direct_imports[0].module,"P196.Direct196Nongrowth.TwoEntryReversedPDepartureTransport");
 eq("direct source exact",A.direct_imports[0].source,H.ident(I.PARENT));
 yes("direct module declaration",I.PARENT.includes("namespace Direct196Nongrowth.TwoEntryReversedPDepartureTransport"));
 eq("closed parent embedded at author seal",A.direct_imports[0].independent_review.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 const pd=JSON.parse(I.PARENT_PEER_DECISION),pr=JSON.parse(I.PARENT_PEER_RECEIPT),binding=A.direct_imports[0].independent_review;
 eq("parent peer exact decision",H.ident(I.PARENT_PEER_DECISION).git_blob,"c61db9b02791f705690f31236f4823f3946e0df8");
 eq("parent peer exact receipt",H.ident(I.PARENT_PEER_RECEIPT).git_blob,"77408b6f6afe31b2f5f04d9a3f5218315fb79455");
 eq("parent review decision binding",binding.decision,H.ident(I.PARENT_PEER_DECISION));
 eq("parent review receipt binding",binding.receipt,H.ident(I.PARENT_PEER_RECEIPT));
 eq("parent review complete binding",binding.complete,pr.complete);
 eq("parent review receipt decision",pr.decision,H.ident(I.PARENT_PEER_DECISION));
 eq("parent review status",pd.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 for(const[k,input]of [["source","PARENT"],["public","PARENT_PUBLIC"],["full","PARENT_FULL"],["API","PARENT_API"]]){
  eq("parent peer selected "+k,pd.selected[k],H.ident(I[input]));
  eq("parent receipt selected "+k,pr.selected[k],H.ident(I[input]));
 }
 eq("complete parent review already closed",C.parent.independent_review,binding);
 eq("history parent binding",JSON.parse(I.HISTORY).parent.independent_review,binding);
 eq("receipt complete identity",R.complete,H.ident(CText));
 eq("receipt decision identity",R.decision,H.ident(M.DECISION.body));
 eq("receipt source identities",R.selected,C.selected);
 eq("source creation explicit absent",V.source_creation.before,"ABSENT_NEW_MODULE");
 eq("audit creation explicit absent",V.public_audit_creation.before,"ABSENT_NEW_AUDIT");
 const ad=V.packed_five_adapter;
 eq("five adapter owner",ad.owner,H.ident(I.PARENT));
 eq("five adapter exact before",ad.before,parentDs.find(d=>d.name==="six_growth_range").declaration);
 eq("five adapter exact after",ad.after,D.five_growth_range.declaration);
 let fw=ad.before;for(const e of ad.substitutions)fw=fw.split(e.before).join(e.after);
 eq("five adapter forward",fw,ad.after);
 let bw=ad.after;for(const e of [...ad.substitutions].reverse())bw=bw.split(e.after).join(e.before);
 eq("five adapter inverse",bw,ad.before);
 eq("five adapter API matches inverse",A.packed_five_adapter,ad);
 eq("exact seven substitutions",ad.substitutions,[
  {before:"six_growth_range",after:"five_growth_range"},
  {before:"previous = 6",after:"previous = 5"},
  {before:"previous = 15",after:"previous = 14"},
  {before:"(upper : h ≤ 14)",after:"(upper : h ≤ 11)"},
  {before:"x + 6",after:"x + 5"},
  {before:"= 6 + 10",after:"= 5 + 10"},
  {before:"packed_growing 6",after:"packed_growing 5"}
 ]);
 const local=(n,s,label)=>yes("source evidence "+label,norm(D[n].declaration).includes(norm(s)));
 local("Cell","lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧ y + 10 * (lo + h) = 2 * x + l + bi","two true NG quotients and balance");
 local("GCell","lo = (x + l) / 10 ∧ b = (x + bi) / 10 ∧ y + 10 * (lo + outer) = x + previous + l + b","growing shift and outer term");
 local("actual_growing_eq","L - i + 1 = L - (i - 1)","positive/interior normalized outer index");
 for(const s of ["true_uv_at W u v q i hu hv cu cv uv vq room","rw [qh i (by omega)] at qc","rw [hp i (by omega)] at hc","rw [pg i (by omega)] at pc"])local("physical_cells",s,s);
 yes("room before physical following maps",D.next_at.body.indexOf("have nextRoom : i + 1 < W")<D.next_at.body.indexOf("physical_cells W P"));
 for(const s of [
  "have g9 : g i = 9 := band.1.1.1",
  "have exitSmall : g j ≤ 4 := exited.1.1.1",
  "nine_band_step P g i ag gend guard",
  "(before (i + 1) (by omega) (by omega)).1.1.1",
  "by simpa only [same] using exited"
 ])local("next_at",s,s);
 for(const n of ["h11_first_step","h11_second_step"]){
  yes("whole starting state first "+n,/^by\s+refine ⟨state, \?_⟩/.test(D[n].body));
  local(n,"ctx hu hv cu cv uv vq limit room state.1 exited before","same maps before and original j "+n);
  local(n,"have retained := cells","whole physical cells retained "+n);
  local(n,"simp only [previous] at qc","growing previous-index normalization "+n);
  local(n,"rw [hl, hb] at hc","actual H inlets "+n);
  local(n,"rw [pl, pb] at pc","actual P inlets "+n);
 }
 local("one_one_zero_zero_guarded","(hc : Cell h p 1 1 hl hb) (pc : Cell p g 0 0 pl pb)","first H1/1 P0/0 complete cells");
 local("one_one_zero_one_guarded","(hc : Cell h p 1 1 hl hb) (pc : Cell p g 0 1 pl pb)","second H1/1 P0/1 complete cells");
 for(const n of ["one_one_zero_zero_guarded","one_one_zero_one_guarded"]){
  local(n,"(domain : g = 9 ∨ g ≤ 4)","derived guard domain "+n);
  local(n,"have hLower : 9 ≤ h","true reflected H bound "+n);
  local(n,"have hl1 : hl = 1","true ordinary H quotient "+n);
 }
 for(const s of [
  "h = 9 ∧ p = 0 ∧ g ≤ 1 ∧ hl = 1 ∧ hb = 1 ∧ pl = 0 ∧ g = pb",
  "h = 10 ∧ p = 1 ∧ 2 ≤ g ∧ g ≤ 3 ∧ hl = 1 ∧ hb = 0 ∧ pl = 0 ∧ g = 2 + pb",
  "h = 10 ∧ p = 2 ∧ g = 4 ∧ hl = 1 ∧ hb = 1 ∧ pl = 0 ∧ pb = 0",
  "h = 11 ∧ p = 4 ∧ g = 9 ∧ hl = 1 ∧ hb = 1 ∧ pl = 0 ∧ pb = 1"
 ])local("one_one_zero_zero_guarded",s,"first complete profile "+s);
 for(const s of [
  "h = 14 ∧ p = 10 ∧ g ≤ 1 ∧ hl = 1 ∧ hb = 1 ∧ pl = 1 ∧ g = pb",
  "h = 15 ∧ p = 11 ∧ 2 ≤ g ∧ g ≤ 3 ∧ hl = 1 ∧ hb = 0 ∧ pl = 1 ∧ g = 2 + pb",
  "h = 15 ∧ p = 12 ∧ g = 4 ∧ hl = 1 ∧ hb = 1 ∧ pl = 1 ∧ pb = 0",
  "h = 14 ∧ p = 9 ∧ g = 9 ∧ hl = 1 ∧ hb = 0 ∧ pl = 0 ∧ pb = 1",
  "h = 16 ∧ p = 14 ∧ g = 9 ∧ hl = 1 ∧ hb = 1 ∧ pl = 1 ∧ pb = 1"
 ])local("one_one_zero_one_guarded",s,"second complete profile "+s);
 local("five_growth_range","(lower : 9 ≤ h) (upper : h ≤ 11)","only justified five range");
 local("five_growth_range","previous + l = 5 + 10 * outer","packed-five actual phase relation");
 local("five_growth_range","rcases parts with small | boundary | high","five retains Q9 split");
 local("five_growth_range","rcases phase with six | fifteen <;> omega","five Q9 ruled out under exact range");
 eq("five exact resulting balance",norm(D.five_growth_range.type),norm("lo = x / 10 ∧ b = x / 10 ∧ x + 5 = h + 9 * (x / 10)"));
 local("h11_first_step","q (i + 1) = 4 ∨ q (i + 1) = 13","first H9 Q4/13");
 eq("two H10 Q5/14 branches",count(D.h11_first_step.body,"q (i + 1) = 5 ∨ q (i + 1) = 14"),2);
 local("h11_first_step","q (i + 1) = 6 ∨ q (i + 1) = 15","first nonlow Q6/15");
 eq("first three low original j joins",count(D.h11_first_step.body,":= lowAt (by omega)"),3);
 eq("first single strict nine join",count(D.h11_first_step.body,":= nineAt g9"),1);
 eq("H15 exact two growing alternatives",norm(D.six_growth_fifteen.type),norm("(x = 18 ∧ lo = 1 ∧ b = 1) ∨ (previous = 6 ∧ l = 0 ∧ outer = 0 ∧ x = 9 ∧ lo = 0 ∧ b = 0 ∧ bi = 0)"));
 eq("H16 exact Q9 alias",norm(D.six_growth_sixteen.type),norm("previous = 6 ∧ l = 0 ∧ outer = 0 ∧ x = 9 ∧ lo = 0 ∧ b = 1 ∧ bi = 1"));
 for(const n of ["six_growth_fifteen","six_growth_sixteen"]){
  local(n,"previous + l = 6 + 10 * outer","packed-six phase "+n);
  local(n,"rcases parts with small | boundary | high","complete Q9 split "+n);
 }
 eq("second all five cases",count(D.h11_second_step.body,"rcases profiles with low0 | low1 | low2 | regular | boundaryNine"),1);
 eq("second three low original j joins",count(D.h11_second_step.body,":= lowAt (by omega)"),3);
 const ss=D.h11_second_step.body,bnd=ss.slice(ss.indexOf("· rcases boundaryNine"));
 yes("boundary strict before room",bnd.indexOf("obtain ⟨nextStrict, _nextBand⟩ := nineAt g9")<bnd.indexOf("have furtherRoom"));
 yes("boundary room before third maps",bnd.indexOf("have furtherRoom : i + 1 + 1 < W")<bnd.indexOf("have further := physical_cells"));
 yes("boundary uses same original ctx and maps",bnd.includes("ctx hu hv cu cv uv vq (by omega) furtherRoom"));
 for(const s of [
  "simp only [previous2] at qc2",
  "rw [q9, out0, back1] at qc2",
  "rw [hl1, hb1] at hc2",
  "rw [pl1, pb1] at pc2"
 ])local("h11_second_step",s,"boundary actual-port rewrite "+s);
 eq("exact Q next upper input",norm(D.nine_zero_one_upper.binders),norm("(x h lo b bi : Nat) (qc : GCell x 9 h 0 1 lo b bi)"));
 eq("exact Q next upper conclusion",norm(D.nine_zero_one_upper.type),"h ≤ 9");
 local("nine_zero_one_upper","have boundary : h = 8 + bi","following Q9 retained in upper bound");
 local("nine_zero_one_upper","by_cases small : x ≤ 8","all small following Q");
 local("nine_zero_one_upper","by_cases nine : x = 9","all boundary following Q");
 local("nine_zero_one_upper","have lo1 : lo = 1","all high following Q");
 local("one_one_one_one_lower","(hc : Cell h p 1 1 hl hb) (pc : Cell p g 1 1 pl pb)","true next H/P lower-bound premises");
 eq("exact next HP lower conclusion",norm(D.one_one_one_one_lower.type),"14 ≤ h");
 local("one_one_one_one_lower","have pLower : 9 ≤ p","P genuine reflected inlet gives bound");
 yes("only nonlow alias further contradiction",bnd.includes("nine_zero_one_upper")&&bnd.includes("one_one_one_one_one_lower")===false&&bnd.includes("one_one_one_one_lower"));
 const low2=D.H11SecondLowAt.body;
 for(const s of [
  "q i = 9 ∧ q (i - 1) = 6 ∧ carry q i = 0",
  "carry q (W - (i - 1)) = 0 ∧ carry q (i + 1) = 0",
  "carry q (W - i) = 0 ∧ carry q (W - (i + 1)) = 0",
  "q i = 18 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1"
 ])local("H11SecondLowAt",s,"retained H15 low growing alternative "+s);
 for(const n of ["H11FirstLowAt","H11SecondLowAt"]){
  local(n,"GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i","complete physical low "+n);
  local(n,"carry h i = 1 ∧ carry h (P - i) = 1","low true H inlets "+n);
  local(n,"carry p i = 0","low true P ordinary "+n);
 }
 local("H11FirstLowAt","carry p (P - i) = 0","first actual P reflected0");
 local("H11SecondLowAt","carry p (P - i) = 1","second actual P reflected1");
 local("actual_reversed_h_rejoin","cells.2.2.1","same retained TrueUVAt projection");
 local("actual_reversed_h_rejoin","⟨Or.inr h14, p9, band, hl, hb, pl, pb","full H14/P9 and all target cuts");
 local("actual_reversed_h_rejoin","rcases qModes with eight | seventeen","both Q rejoin alternatives");
 const ownerDs=S.scan(I.H_CHANGED),owner=ownerDs.find(d=>d.name==="ReversedHNineAt"),transport=ownerDs.find(d=>d.name==="reversed_h_to_existing_exit");
 eq("exact reused owner definition",U.exact_rejoin.owner_complete_definition,owner.declaration);
 eq("exact rejoin adapter supplied",U.exact_rejoin.adapter,D.actual_reversed_h_rejoin.declaration);
 eq("actual existing owner source",U.exact_rejoin.owner_source,H.ident(I.H_CHANGED));
 local("H11RejoinData",current+" ∧ GrowingCoupledLowExit W P q h p g j ∧ (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t)","whole current/exit/before first");
 local("H11RejoinData","j = i + 1 ∧ H11FirstLowAt","first same j alternative");
 local("H11RejoinData","j = i + 2 ∧ H11SecondLowAt","second same j alternative");
 local("H11RejoinData","i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 6 11 4 1 1 0 1","complete intermediate state");
 local("H11RejoinData","i + 2 < j ∧ H4NineAt W P q h p g u v (i + 2) 8 14 9 1 0 0 1","complete second strict state");
 local("H11RejoinData","ReversedHNineAt W P q h p g u v (i + 2) ∧ ReversedHExitData W P q h p g u v (i + 2) j","whole reused exit result");
 const macro=D.h11_rejoin_to_existing_exit.body;
 yes("whole macro retained first",/^by\s+refine ⟨state, exited, before, \?_⟩/.test(macro));
 eq("one first step call",count(macro,"h11_first_step W P"),1);
 eq("one second step call",count(macro,"h11_second_step W P"),1);
 eq("one existing exit transport call",count(macro,"reversed_h_to_existing_exit W P"),1);
 local("h11_rejoin_to_existing_exit","ctx hu hv cu cv uv vq (by omega) room endMatched exited endBefore","same22 rejoin transport supply");
 local("h11_rejoin_to_existing_exit","have twice : i + 1 + 1 = i + 2","exact second-step index");
 local("h11_rejoin_to_existing_exit","exact before t (by omega) hi","same original before restriction");
 local("h11_rejoin_to_existing_exit","exact Or.inr ⟨endStrict, endState, transported.1, transported.2⟩","whole reused predicate and exit retained");
 yes("no fresh selected return or stronger endpoint",!/\bFirstGReturn\b|\bPostReturn\b|\bNat\.find\b|\bClassical\.choose\b/.test(masked));
 for(const x of U.public_arguments){
  const d=D[x.name];yes("supply exact named declaration "+x.name,!!d);if(!d)continue;
  for(const key of ["binders","args","arity","type"])eq("supply full public "+x.name+" "+key,x[key],d[key]);
 }
 eq("all new supply predicates",U.new_predicate_fields.map(d=>d.name),["H11FirstLowAt","H11SecondLowAt","H11RejoinData"]);
 for(const f of U.new_predicate_fields){
  eq("supply full definition binder "+f.name,norm(f.binders),norm(D[f.name].binders));
  eq("supply full definition body "+f.name,norm(f.body),norm(D[f.name].body));
  eq("one fully scoped definition field "+f.name,f.fields,[{scope:"ENTIRE_BOUND_DEFINITION",text:D[f.name].body}]);
 }
 const history=JSON.parse(I.HISTORY);
 eq("author no candidate changes after publication",history.selected_source_edits_after_publication,0);
 eq("author observation list retained",history.observations,[]);
 eq("author report byte-exact reproduction",authorObserved,M.REPORT.body);
 const ar=JSON.parse(authorObserved);eq("author1799 reproduced",[ar.passed,ar.total],[1799,1799]);eq("author failures",ar.failed,[]);
 eq("all40 author topics",JSON.parse(I.TOPICS).count,40);
 for(const[k,v]of Object.entries(A.execution))eq("source-only execution "+k,v,0);
 return {schema:"p196.295.h11-rejoin.independent-checks.v1",scope:"SOURCE_DATA_ONLY_NOT_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}

