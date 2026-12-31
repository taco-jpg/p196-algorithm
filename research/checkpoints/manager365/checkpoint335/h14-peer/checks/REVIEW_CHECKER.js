function reviewH14Departure(H,S,P,I,CText,RText,extra,authorObserved){
 const checks=[],norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const short=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>180?{identity:H.ident(s),form:typeof v==="string"?"TEXT":"JSON"}:v;};
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:short(a),expected:short(b)});
 const yes=(name,v)=>checks.push({name,pass:!!v});
 const count=(s,t)=>s.split(t).length-1;
 const C=JSON.parse(CText),R=JSON.parse(RText),M=Object.fromEntries(C.members.map(m=>[m.key,m]));
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),U=JSON.parse(I.SUPPLY),IM=JSON.parse(M.INPUT_MAP.body);
 const ds=S.scan(I.SOURCE),D=Object.fromEntries(ds.map(d=>[d.name,d])),pubDs=ds.filter(d=>!d.private);
 const pb=P.blocks(I.PUBLIC),fa=P.blocks(I.FULL),pa=P.blocks(I.PARENT_FULL);
 const ns="Direct196Nongrowth.TwoEntryReversedPDepartureTransport";
 eq("author complete full identity",H.ident(CText),{bytes:1812577,sha256:"d7e99de981a378b4c83dfd10036b39b289d8f5d4e140605fc16f84e96cc86d79",git_blob:"6a27e1dad240b98c4b8989cd751368bf496f0c5e"});
 eq("author receipt pin",H.ident(RText).git_blob,"5055208ecb46f8687608ccbce31136c75278109d");
 eq("author member count",C.members.length,16);
 for(const m of C.members)eq("whole author member "+m.key,H.ident(m.body),m.identity);
 eq("input count",Object.keys(I).length,27);
 for(const[k,v]of Object.entries(IM.inputs))eq("exact frozen input "+k,H.ident(I[k]),v.identity);
 for(const k of ["SOURCE","PUBLIC","FULL","API","INVERSE","SUPPLY","ARGUMENT","TOPICS","HISTORY"])eq("embedded current input "+k,M[k].body,I[k]);
 eq("selected source exact",H.ident(I.SOURCE),C.selected.source);
 eq("selected public exact",H.ident(I.PUBLIC),C.selected.public);
 eq("selected full exact",H.ident(I.FULL),C.selected.full);
 eq("source pin",H.ident(I.SOURCE).git_blob,"0a33b960d6510e00690f93c54aec182b6fe13890");
 eq("single direct import",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedPNineTransport"]);
 eq("only source options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("public declarations",pubDs.map(d=>d.name),["ReversedPHighLowAt","ReversedPHighStepData","reversed_p_departure_step"]);
 eq("public arities",pubDs.map(d=>d.arity),[9,10,22]);
 eq("all selected declarations",ds.length,13);
 eq("private declarations",ds.filter(d=>d.private).length,10);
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
 eq("public exact inventory",inv(pb),{queries:3,arguments:41,bodies:2});
 eq("parent exact inventory",inv(pa),{queries:343,arguments:3051,bodies:193});
 eq("full exact inventory",inv(fa),{queries:346,arguments:3092,bodies:195});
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
 eq("private donor count",A.copied_private.length,8);
 for(const d of A.copied_private){
  yes("literal selected helper "+d.name,I.SOURCE.includes(d.declaration));
  yes("literal defining helper "+d.name,I[d.input].includes(d.declaration));
  eq("helper exact owner "+d.name,d.owner,H.ident(I[d.input]));
 }
 const prior=cache.PARENT.find(x=>x.name==="reversed_p_eight_step");
 eq("same22 caller binders",D.reversed_p_departure_step.binders,prior.binders.replace("H4NineAt W P q h p g u v i 8 9 9 0 1 1 0","ReversedPDepartureAt W P q h p g u v i"));
 eq("same22 ordered arguments",D.reversed_p_departure_step.args,["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","state","exited","before"]);
 eq("supply exact prior body",U.parent_departure.body,cache.PARENT.find(d=>d.name==="ReversedPDepartureAt").body.replace(/\s+$/,""));
 eq("supply actual state body",norm(U.true_state.body),norm(cache.H4_PARENT.find(d=>d.name==="H4NineAt").body));
 eq("supply all physical cells",norm(U.true_state.cells),norm(cache.H4_PARENT.find(d=>d.name==="H4CellsAt").body));
 eq("supply physical owner",U.true_state.owner,H.ident(I.H4_PARENT));
 eq("supply complete input before",U.binder_transport.old,prior.binders);
 eq("supply complete input after",U.binder_transport.new,D.reversed_p_departure_step.binders);
 for(const d of pubDs.filter(d=>d.kind==="def")){
  const x=U.new_predicate_fields.find(f=>f.name===d.name);
  eq("supply complete predicate binders "+d.name,norm(x.binders),norm(d.binders));
  eq("supply complete predicate body "+d.name,norm(x.body),norm(d.body));
 }
 eq("original parent pending label retained",A.direct_imports[0].independent_review,"ROOT_PENDING_AT_CONSTRUCTION");
 eq("original carrier parent pending retained",C.parent.independent_review,"ROOT_PENDING_AT_CONSTRUCTION");
 const pd=JSON.parse(extra.PARENT_PEER_DECISION),pr=JSON.parse(extra.PARENT_PEER_RECEIPT);
 eq("additive peer decision pin",H.ident(extra.PARENT_PEER_DECISION).git_blob,"45d7ef92f4ac5d6d5a3ba70e5662ec5b3b5bb174");
 eq("additive peer exact parent source",pd.selected.source,H.ident(I.PARENT));
 eq("additive peer exact parent full",pd.selected.full,H.ident(I.PARENT_FULL));
 eq("additive peer exact parent API",pd.selected.API,H.ident(I.PARENT_API));
 eq("additive peer source-only status",pd.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("additive receipt exact decision",pr.decision,H.ident(extra.PARENT_PEER_DECISION));
 eq("additive receipt exact parent source",pr.selected.source,H.ident(I.PARENT));
 const local=(n,s,label)=>yes("physical source check "+label,norm(D[n].declaration).includes(norm(s)));
 local("Cell","lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧ y + 10 * (lo + h) = 2 * x + l + bi","NG two quotients and complete emission");
 local("GCell","lo = (x + l) / 10 ∧ b = (x + bi) / 10 ∧ y + 10 * (lo + outer) = x + previous + l + b","shifted growing outer carry");
 local("actual_ng_cell","L - 1 - i = L - (i + 1)","true NG reflected normalization");
 local("actual_growing_eq","L - i + 1 = L - (i - 1)","true growing reflected normalization");
 for(const s of ["true_uv_at W u v q i hu hv cu cv uv vq room","actual_growing_cell W q i aq qend positive room","actual_ng_cell P h i ah hend (by omega)","actual_ng_cell P p i ap pend (by omega)","rw [qh i (by omega)] at qc","rw [hp i (by omega)] at hc","rw [pg i (by omega)] at pc"])
  local("physical_cells",s,s);
 const nxt=D.next_at.body,step=D.reversed_p_departure_step.body;
 yes("derive room before any next map",nxt.indexOf("have nextRoom : i + 1 < W")<nxt.indexOf("physical_cells W P"));
 local("next_at","have g9 : g i = 9 := band.1.1.1","same current nine");
 local("next_at","have exitSmall : g j ≤ 4 := exited.1.1.1","same supplied low");
 local("next_at","nine_band_step P g i ag gend guard","full original guard supplies domain");
 local("next_at","(before (i + 1) (by omega) (by omega)).1.1.1","original before fixes low index");
 local("next_at","by simpa only [same] using exited","full original low returned");
 local("next_at","growing_nine_at W P q h p g (i + 1) ctx","full continued growing state");
 yes("whole departure first in predicate",norm(D.ReversedPHighStepData.body).startsWith(norm("ReversedPDepartureAt W P q h p g u v i ∧")));
 yes("whole departure first in proof",/^by\s+refine ⟨state, \?_⟩/.test(step));
 local("reversed_p_departure_step","ctx hu hv cu cv uv vq limit room state.1 exited before","same supplier arguments");
 eq("one next supplier call",count(step,"next_at W P"),1);
 local("reversed_p_departure_step","q i = 6 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0","actual prior6");
 local("reversed_p_departure_step","q i = 15 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1","actual prior15");
 local("reversed_p_departure_step","rw [hl, hb] at hc","true H1/1 inlet");
 local("reversed_p_departure_step","rw [pl, pb] at pc","true P1/0 inlet");
 local("one_one_one_zero_guarded","(hc : Cell h p 1 1 hl hb) (pc : Cell p g 1 0 pl pb) (domain : g = 9 ∨ g ≤ 4)","guarded scalar exact full premises");
 for(const s of ["have hLower : 9 ≤ h","have hl1 : hl = 1","have pUpper : p ≤ 9","by_cases p9 : p = 9","have pSmall : p ≤ 1","by_cases p0 : p = 0"])local("one_one_one_zero_guarded",s,s);
 for(const s of ["h = 9 ∧ p = 0 ∧ 1 ≤ g ∧ g ≤ 2 ∧ hl = 1 ∧ hb = 1 ∧ pl = 0 ∧ g = 1 + pb","h = 10 ∧ p = 1 ∧ 3 ≤ g ∧ g ≤ 4 ∧ hl = 1 ∧ hb = 0 ∧ pl = 0 ∧ g = 3 + pb","h = 11 ∧ p = 4 ∧ hl = 1 ∧ hb = 1 ∧ pl = 0 ∧ pb = 0","h = 14 ∧ p = 9 ∧ hl = 1 ∧ hb = 0 ∧ pl = 1 ∧ pb = 0"])
  local("one_one_one_zero_guarded",s,"complete correlated profile "+s);
 local("six_growth_range","previous + l = 6 + 10 * outer","packed-six actual relation");
 local("six_growth_range","packed_growing 6","same growing helper");
 local("six_growth_range","rcases parts with small | boundary | high","Q9 retained separately");
 local("six_growth_range","rcases phase with six | fifteen <;> omega","both Q9 previous phases");
 eq("exact packed-six conclusion",norm(D.six_growth_range.type),norm("lo = x / 10 ∧ b = x / 10 ∧ x + 6 = h + 9 * (x / 10)"));
 for(const s of ["q (i + 1) = 3 ∨ q (i + 1) = 12","q (i + 1) = 4 ∨ q (i + 1) = 13","q (i + 1) = 5 ∨ q (i + 1) = 14","q (i + 1) = 8 ∨ q (i + 1) = 17"])local("reversed_p_departure_step",s,"actual next Q "+s);
 eq("four same growing applications",count(step,":= six_growth_range"),4);
 eq("both low branches use supplied exit",count(step,":= lowAt"),2);
 eq("both high branches use same before",count(step,":= nineAt g9"),2);
 local("ReversedPHighLowAt","GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i","whole physical low");
 for(const s of ["carry h i = 1","carry h (P - i) = 1","carry p i = 1","carry p (P - i) = 0","carry h (i + 1) = 1","carry p (i + 1) = 0","g i = 2 * p i + 1 + carry p (P - (i + 1))","carry q (i + 1) = q i / 10","carry q (W - i) = q i / 10","q (i - 1) = 6","q (i - 1) = 15"])local("ReversedPHighLowAt",s,"retained low port "+s);
 local("ReversedPHighStepData","j = i + 1 ∧ ReversedPHighLowAt","terminal same-j arm");
 local("ReversedPHighStepData","i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 5 11 4 1 1 0 0","open H11/P4 correct cuts");
 local("ReversedPHighStepData","i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 8 14 9 1 0 1 0","open H14/P9 changed reflected cut");
 yes("no further-map room silently used",!step.includes("furtherRoom")&&!step.includes("physical_cells"));
 const corr=JSON.parse(M.OBSERVER_CORRECTION.body),initial=JSON.parse(extra.INITIAL_REPORT);
 eq("original1624 report",[initial.passed,initial.total],[1624,1625]);
 eq("original only leading-by mismatch",initial.failed.map(f=>f.name),["proof preserves current first"]);
 eq("original checker exact identity",H.ident(extra.INITIAL_CHECKER),corr.original_checker);
 eq("original report exact identity",H.ident(extra.INITIAL_REPORT),corr.original_report);
 eq("observer correction forward",extra.INITIAL_CHECKER.replace(corr.before,corr.after),M.CHECKER.body);
 eq("observer correction reverse",M.CHECKER.body.replace(corr.after,corr.before),extra.INITIAL_CHECKER);
 for(const k of ["source_changes","audit_changes","API_changes","inverse_changes"])eq("observer no candidate "+k,corr[k],0);
 eq("author report byte-exact",authorObserved,M.REPORT.body);
 const ar=JSON.parse(authorObserved);eq("author1625 reproduced",[ar.passed,ar.total],[1625,1625]);eq("author no failed checks",ar.failed,[]);
 return {schema:"p196.295.high-p.independent-checks.v1",scope:"SOURCE_DATA_ONLY_NOT_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}