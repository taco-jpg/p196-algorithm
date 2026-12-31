function peerP1Zero(H,S,P,I,CText,RText,authorObserved){
  const checks=[], norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
  const short=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>400?{identity:H.ident(s),form:typeof v==="string"?"TEXT":"JSON"}:v;};
  const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:short(a),expected:short(b)});
  const yes=(name,p,details)=>checks.push({name,pass:!!p,...(details===undefined?{}:{details})});
  const count=(s,t)=>s.split(t).length-1;
  const C=JSON.parse(CText),receipt=JSON.parse(RText),M=Object.fromEntries(C.members.map(x=>[x.key,x]));
  const manifest=JSON.parse(M.INPUT_MAP.body),api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE);
  const source=I.SOURCE,ds=S.scan(source),by=Object.fromEntries(ds.map(d=>[d.name,d])),pubDs=ds.filter(d=>!d.private);
  const pubs=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),old=P.blocks(I.PARENT_FULL);
  const ns="Direct196Nongrowth.TwoEntryReversedPNineTransport";
  eq("exact author complete",H.ident(CText),{bytes:2890806,sha256:"5dfc2d8e86508f219c71ca371017facae45094544c8d2398c8c592433d4445b8",git_blob:"7158d282075970098a2fcc069eccf9197c334264"});
  eq("exact author receipt",H.ident(RText).git_blob,"b37abe36a74cecddc4c164f81ad0a3341bb9b54b");
  eq("author member cardinality",C.members.length,23);
  for(const m of C.members)eq("whole author member "+m.key,H.ident(m.body),m.identity);
  for(const [k,v] of Object.entries(manifest.inputs))eq("exact input "+k,H.ident(I[k]),v.identity);
  eq("31 frozen input bodies",Object.keys(I).length,31);
  for(const k of ["SOURCE","PUBLIC","FULL","API","INVERSE","SUPPLY","ARGUMENT","TOPICS","HISTORY","ONE_STEP","PARENT_PEER_DECISION","PARENT_PEER_RECEIPT"])
    eq("input same embedded body "+k,I[k],M[k].body);
  eq("selected source pin",H.ident(source).git_blob,"dec0171ad5edab2449d271533635f1592af00271");
  eq("only direct source import",source.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedHFourTransport"]);
  eq("source option inventory",source.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  eq("all public declaration names",pubDs.map(d=>d.name),["ReversedPEightLowAt","reversed_p_eight_step","ReversedPNineAt","ReversedPLowAt","ReversedPDepartureAt","ReversedPStepData","ReversedPWalk","ReversedPExitData","reversed_p_step","reversed_p_to_existing_exit","reversed_p_eight_to_existing_exit"]);
  eq("public arities",pubDs.map(d=>d.arity),[9,22,9,9,9,10,10,10,22,22,22]);
  eq("source full declaration count",ds.length,28);
  eq("private declaration count",ds.filter(d=>d.private).length,17);
  eq("public definition count",pubDs.filter(d=>d.kind==="def").length,7);
  const masked=P.mask(source);
  yes("no admitted or native proof extension",!/\b(?:axiom|sorry|admit|native_decide|unsafe|run_tac|elab)\b/.test(masked));
  yes("no unavailable tactic or minimum",!/\bby_contra\b|\bNat\.find\b/.test(masked));
  yes("no added actual witness or return selection",!/\bCanonical\b|\borbit\b|previous_columns|canonical_step_digits|FirstGReturn|PostReturn|growing_first_low_exit_by_center/.test(masked));
  yes("no imposed specialized UV phase",!/\bTenCarryPhaseAt\b|\bTenPhaseMiddleAt\b/.test(masked));
  eq("new source axiom query list",source.match(/^#print axioms .+$/gm)||[],api.source_query_inventory.map(x=>"#print axioms "+x));
  for(const d of ds){
    const a=[...api.public,...api.private].find(x=>x.name===d.name);
    yes("API owns declaration "+d.name,!!a);
    if(!a)continue;
    for(const k of ["header","binders","type","body","declaration"])
      eq("independent source/API "+d.name+" "+k,norm(d[k]),norm(a[k]));
    eq("independent source/API "+d.name+" ordered arguments",d.args,a.args);
    eq("independent source/API "+d.name+" arity",d.arity,a.arity);
    if(!d.private)eq("independent source/API "+d.name+" qualified name",d.qualified,a.qualified);
  }
  function inventory(bs){return {queries:bs.length,arguments:bs.reduce((n,b)=>n+b.args.length,0),bodies:bs.filter(b=>/\brfl\b/.test(b.proof)||(/constructor/.test(b.proof)&&/h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(b.proof))).length};}
  eq("independent public inventory",inventory(pubs),{queries:11,arguments:154,bodies:7});
  eq("independent parent inventory",inventory(old),{queries:332,arguments:2897,bodies:186});
  eq("independent full inventory",inventory(full),{queries:343,arguments:3051,bodies:193});
  eq("full requests match parsed order",[...I.FULL.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),full.map(b=>b.query));
  eq("complete full query API",full.map(b=>b.query),api.full_query_inventory);
  for(let k=0;k<old.length;k++){
    eq("legacy assertion bytes "+k,full[k].block,old[k].block);
    eq("legacy ordered arguments "+k,full[k].args,old[k].args);
    eq("legacy full result type "+k,full[k].type,old[k].type);
    eq("legacy axiom request "+k,full[k].query,old[k].query);
  }
  for(let k=0;k<pubDs.length;k++){
    const d=pubDs[k],b=pubs[k],f=full[old.length+k];
    eq("public query owns "+d.name,b.query,d.qualified);
    eq("public complete binders "+d.name,norm(b.binders),norm(d.binders));
    eq("public all ordered arguments "+d.name,b.args,d.args);
    const expected=d.kind==="def"?`${d.qualified} ${d.args.join(" ")} ↔ (${d.body})`:d.type;
    eq("public complete type/body "+d.name,norm(b.type),norm(expected));
    eq("public full proof application "+d.name,norm(b.proof),norm(d.kind==="def"?"exact Iff.rfl":`exact ${d.qualified} ${d.args.join(" ")}`));
    eq("appended full assertion "+d.name,f.block,b.block);
    eq("appended full query "+d.name,f.query,b.query);
    yes("public own namespace precedes "+d.name,b.opens.includes(ns));
    yes("full own namespace precedes "+d.name,f.opens.includes(ns));
  }
  const cache={};
  for(const k of new Set(api.used_public.map(d=>d.input)))cache[k]=S.scan(I[k]);
  for(const d of api.used_public){
    const o=cache[d.input].find(x=>x.name===d.name);
    yes("used source exists "+d.qualified,!!o);
    if(!o)continue;
    eq("used actual owner "+d.qualified,H.ident(I[d.input]),d.source_identity);
    for(const k of ["header","binders","type","body","declaration"])
      eq("used literal contract "+d.qualified+" "+k,norm(o[k]),norm(d[k]));
    eq("used owner qualification "+d.name,o.qualified,d.qualified);
    eq("used owner ordered arguments "+d.name,o.args,d.args);
    const b=full.find(x=>x.query===d.qualified);
    yes("used full query present "+d.name,!!b);
    if(b){
      eq("used complete audited arguments "+d.name,b.args,o.args);
      eq("used complete audited binders "+d.name,norm(b.binders),norm(o.binders));
      eq("used full result/body "+d.name,norm(b.type),norm(o.kind==="def"?`${o.qualified} ${o.args.join(" ")} ↔ (${o.body})`:o.type));
      eq("used exact audit application "+d.name,norm(b.proof).replace(/^exact @/,"exact "),norm(o.kind==="def"?"exact Iff.rfl":`exact ${o.qualified} ${o.args.join(" ")}`));
    }
  }
  for(const d of api.primitive_used){
    yes("primitive exact defining span "+d.name,I.FOUNDATION.includes(d.declaration));
    eq("primitive source identity "+d.name,H.ident(I.FOUNDATION),d.source_identity);
    const b=full.find(x=>x.query===d.qualified);
    yes("primitive complete audit query "+d.name,!!b);
    if(!b)continue;
    eq("primitive ordered binders "+d.name,norm(b.binders),norm(d.binders));
    eq("primitive ordered arguments "+d.name,b.args,d.args);
    if(d.name!=="carry"){
      const expected=d.kind==="def"?`${d.qualified} ${d.args.join(" ")} ↔ (${d.body})`:d.type;
      eq("primitive full type/body "+d.name,norm(b.type),norm(expected));
    }else{
      eq("declared carry recursive body",norm(b.type),norm("DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)"));
      eq("declared carry proof",norm(b.proof),"funext n cases n <;> rfl");
    }
  }
  yes("declared carry owner used throughout full audit",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
  eq("full audit exact prefix and inherited body and suffix",I.FULL,inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix);
  eq("full audit backward restoration",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
  eq("full inherited identity",inv.full_audit.before_identity,H.ident(I.PARENT_FULL));
  eq("full current identity",inv.full_audit.after_identity,H.ident(I.FULL));
  yes("no late audit import",I.FULL.indexOf("\nimport ",I.FULL.indexOf("example"))===-1);
  eq("public creation exact",inv.public_audit_creation.added_body,I.PUBLIC);
  eq("first step creation exact",inv.initial_source_creation.added_body,I.ONE_STEP);
  const sx=inv.source_extension;
  yes("original source final namespace",I.ONE_STEP.endsWith(sx.before_end));
  eq("source extension forward",I.ONE_STEP.slice(0,-sx.before_end.length)+sx.added_body+sx.before_end,source);
  eq("source extension reverse",source.slice(0,source.length-sx.before_end.length-sx.added_body.length)+sx.before_end,I.ONE_STEP);
  eq("source extension before identity",sx.before_identity,H.ident(I.ONE_STEP));
  eq("source extension after identity",sx.after_identity,H.ident(source));
  for(const d of inv.unchanged_one_step_public){
    yes("early public literal preimage "+d.name,I.ONE_STEP.includes(d.declaration));
    yes("early public literal selected "+d.name,source.includes(d.declaration));
  }
  for(const d of api.copied_private){
    yes("private copied selected span "+d.name,source.includes(d.declaration));
    yes("private copied original span "+d.name,I[d.input].includes(d.declaration));
    eq("private exact donor identity "+d.name,d.owner,H.ident(I[d.input]));
  }
  eq("copied helper count",api.copied_private.length,12);
  const ad=inv.one_adapter;
  eq("exact three adapter changes",ad.edits,[["h4_reversed_p_step","reversed_p_one_step"],["(state : H4NineAt W P q h p g u v i 1 4 9 0 1 1 0)","(state : H4NineAt W P q h p g u v i 1 9 9 0 1 1 0)"],["_h4","_oldH9"]]);
  let forward=ad.before,reverse=ad.after;
  for(const [a,b] of ad.edits){eq("unique adapter preimage "+a,count(forward,a),1);forward=forward.replace(a,b);}
  for(const [a,b] of [...ad.edits].reverse()){eq("unique adapter image "+b,count(reverse,b),1);reverse=reverse.replace(b,a);}
  eq("adapter exact forward",forward,ad.after);eq("adapter exact reverse",reverse,ad.before);
  yes("adapter whole defining donor",I.PARENT.includes(ad.before));
  yes("adapter whole selected proof",source.includes(ad.after));
  eq("adapter API binding",api.adapted_private,ad);
  eq("unused current H9 hypothesis count",count(by.reversed_p_one_step.body,"_oldH9"),1);
  eq("uniform binder change only state",by.reversed_p_to_existing_exit.binders,cache.H_CHANGED.find(d=>d.name==="reversed_h_to_existing_exit").binders.replaceAll("ReversedHNineAt","ReversedPNineAt"));
  const ordered=["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","state","exited","before"];
  for(const n of ["reversed_p_eight_step","reversed_p_step","reversed_p_to_existing_exit","reversed_p_eight_to_existing_exit"])
    eq("same complete22 interface "+n,by[n].args,ordered);
  const peer=JSON.parse(I.PARENT_PEER_DECISION),pr=JSON.parse(I.PARENT_PEER_RECEIPT);
  eq("parent closed peer status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("parent same source",peer.selected.SOURCE,H.ident(I.PARENT));
  eq("parent same full audit",peer.selected.FULL,H.ident(I.PARENT_FULL));
  eq("parent same API",peer.selected.API,H.ident(I.PARENT_API));
  eq("parent receipt decision",pr.decision,H.ident(I.PARENT_PEER_DECISION));
  eq("parent closed decision pinned",api.direct_imports[0].independent_decision,"d41e5fa55b231df9a9acc6e5d7553f82ee977f76");
  eq("parent pending-at-construction preserved",api.direct_imports[0].construction_time_independent_review,"FENCE_BINDING_REVIEW_PENDING_FINAL_AT_CONSTRUCTION");
  eq("parent current complete reference",C.parent.independent_complete,"19226e765ef191a8d54b2e557e1cd8c26b4be7e9");
  const local=(n,s,label)=>yes("local source check "+label,norm(by[n].declaration).includes(norm(s)));
  local("Cell","lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧ y + 10 * (lo + h) = 2 * x + l + bi","NG two quotients and balanced equation");
  local("GCell","lo = (x + l) / 10 ∧ b = (x + bi) / 10 ∧ y + 10 * (lo + outer) = x + previous + l + b","G shifted outer term retained");
  local("actual_ng_cell","have index : L - 1 - i = L - (i + 1) := by omega","NG true reflection normalization");
  local("actual_growing_eq","have index : L - i + 1 = L - (i - 1) := by omega","G true reflection normalization");
  for(const s of ["true_uv_at W u v q i hu hv cu cv uv vq room","actual_growing_cell W q i aq qend positive room","actual_ng_cell P h i ah hend (by omega)","actual_ng_cell P p i ap pend (by omega)","rw [qh i (by omega)] at qc","rw [hp i (by omega)] at hc","rw [pg i (by omega)] at pc"])
    local("physical_cells",s,"physical "+s);
  const nx=by.next_at.body,ei=by.reversed_p_eight_step.body,ind=by.reversed_p_to_existing_exit.body;
  yes("derive first room before physical map",nx.indexOf("have nextRoom : i + 1 < W")<nx.indexOf("physical_cells W P"));
  local("next_at","have strict : i < j","same low excludes current endpoint");
  local("next_at","nine_band_step P g i ag gend guard","original whole guard used");
  local("next_at","(before (i + 1) (by omega) (by omega)).1.1.1","same before selects first low");
  local("next_at","by simpa only [same] using exited","same original low retained");
  const t0=ei.indexOf("· rcases twelve"),t1=ei.indexOf("· rcases fourteen",t0),twelve=ei.slice(t0,t1);
  yes("H12 G9 strictly before candidate extra room",twelve.indexOf("nineAt g9")<twelve.indexOf("have furtherRoom"));
  yes("H12 extra room before following map",twelve.indexOf("have furtherRoom : i + 1 + 1 < W")<twelve.indexOf("physical_cells W P"));
  for(const s of ["rw [hl1, hb0] at fhc","rw [pl0, pb0] at fpc","furtherDomain","nine_band_step P g (i + 1) ag gend guard","have lower := four_growth_lower","have upper := one_zero_zero_zero_small"])
    yes("H12 exact physical contradiction component "+s,twelve.includes(s));
  local("four_growth_lower","packed_growing 4","H12 growing lower includes full boundary case");
  local("four_growth_lower","small | boundary | high","H12 Q9 boundary not dropped");
  local("one_zero_zero_zero_small","(hc : Cell h p 1 0 hl hb) (pc : Cell p g 0 0 pl pb) (domain : g = 9 ∨ g ≤ 4) : h ≤ 1","H12 following H/P guard bound");
  local("eight_growth_range","rcases phase with eight | seventeen <;> omega","Q9 both true previous alternatives");
  local("zero_one_one_zero_guarded","h = 12 ∧ p = 4 ∧ hl = 1 ∧ hb = 0 ∧ pl = 0 ∧ pb = 0","H12/P4 not omitted before contradiction");
  local("zero_one_one_zero_guarded","h = 14 ∧ p = 9 ∧ hl = 1 ∧ hb = 1 ∧ pl = 1 ∧ pb = 0","H14/P9 full residual");
  local("ReversedPEightLowAt","(q i = 2 ∨ q i = 11)","eight-start low Q2/11");
  local("ReversedPEightLowAt","g i = 1 + 2 * p i + carry p (P - (i + 1))","complete low correlation");
  local("ReversedPEightLowAt","(q (i - 1) = 17 ∧ carry q i = 1 ∧ carry q (W - (i - 1)) = 1)","same previous and outer cut");
  local("reversed_p_one_step","¬ FlatNineAt P h p g (i + 1)","P1/0 is not P0/1");
  local("reversed_p_one_step","one_growth_ten","Q1-start low actual Q9 boundary retained");
  eq("full departure is exact H14/P9",norm(by.ReversedPDepartureAt.body),norm("H4NineAt W P q h p g u v i 6 14 9 1 1 1 0"));
  eq("walk complete state at each strict earlier index",norm(by.ReversedPWalk.body),norm("∀ t, t < count → ReversedPNineAt W P q h p g u v (i + t)"));
  for(const s of ["GrowingCoupledLowExit W P q h p g j ∧","∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s","∃ count, 0 < count ∧ i + count ≤ j","ReversedPWalk W P q h p g u v i count","ReversedPStepData W P q h p g u v (i + count - 1) j","i + count = j ∧ ReversedPLowAt","i + count < j ∧ ReversedPDepartureAt"])
    local("ReversedPExitData",s,"exit retention "+s);
  for(const s of ["∀ fuel start, start + fuel = j","induction fuel with","have same : start = j","exact one.1.1.1.1","exact eight.1.1.1.1","have low : g j ≤ 4 := exited.1.1.1","rcases step.2 with low | departure | continued","ih (start + 1) (by omega) nextState beforeNext","have endIndex : start + (count + 1) = (start + 1) + count","have lastIndex : start + (count + 1) - 1 = (start + 1) + count - 1","have older := walk (t - 1) (by omega)","simpa only [lastIndex] using lastStep","simpa only [endIndex] using outcome","refine ⟨state, exited, before, ?_⟩","seek (j - i) i (by omega) state before"])
    local("reversed_p_to_existing_exit",s,"same-j induction "+s);
  eq("two immediate count-one cases",count(ind,"refine ⟨1, by decide, by omega"),2);
  local("reversed_p_eight_to_existing_exit","limit room (Or.inr state) exited before","entry injects same eight state");
  local("reversed_p_eight_to_existing_exit","exact ⟨state, retained.2⟩","whole entry retained first");
  const initial=JSON.parse(M.INITIAL_REPORT.body),correction=JSON.parse(M.CHECKER_CORRECTION.body),recovery=JSON.parse(M.RECOVERY.body);
  eq("initial observer report1713/1714",[initial.passed,initial.total],[1713,1714]);
  eq("only initial failure identity-shape comparison",initial.failed.map(x=>x.name),["private adapter owner"]);
  eq("observer correction no source change",correction.source_changes,0);
  eq("observer correction no audit change",correction.audit_changes,0);
  eq("observer correction exact forward",M.INITIAL_CHECKER.body.replace(correction.before,correction.after),M.CHECKER.body);
  eq("observer correction exact reverse",M.CHECKER.body.replace(correction.after,correction.before),M.INITIAL_CHECKER.body);
  eq("unknown interrupted publication preserved",recovery.interrupted_complete_publication.status,"UNKNOWN");
  eq("unknown carrier has no identity claim",recovery.interrupted_complete_publication.complete_identity_claimed,false);
  eq("reproduced author report exact",authorObserved,M.REPORT.body);
  eq("reproduced author counts",[JSON.parse(authorObserved).passed,JSON.parse(authorObserved).total],[1714,1714]);
  eq("reproduced author failure inventory",JSON.parse(authorObserved).failed,[]);
  return {schema:"p196.295.p1zero.independent-source-checks.v1",scope:"SOURCE_DATA_ONLY_NOT_LEAN_OR_ENUMERATION",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}