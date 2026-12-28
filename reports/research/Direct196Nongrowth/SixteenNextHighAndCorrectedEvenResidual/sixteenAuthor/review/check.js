return function check(input,H,U){
 const checks=[];const ok=(scope,name,pass,evidence)=>checks.push({scope,name,pass:!!pass,evidence});
 const n=s=>s.replace(/\s+/g," ").trim(),b=input.bodies;
 const has=(scope,k,s,name)=>ok(scope,name,n(b[k]).includes(n(s)),{file:k,fragment:s});
 for(const[k,s]of Object.entries(b))ok("binding","exact "+k,JSON.stringify(H.textPin(s))===JSON.stringify(input.pins[k]),input.pins[k]);
 const l=U.signature(b.localSource,"nongrowing_fourteen_next_high"),la=U.signature(b.localAudit.replace(/\bexample\b/,"theorem local_import"),"local_import");
 const g=U.signature(b.globalSource,"global_not_nine_fifteen_sixteen_next_high"),ga=U.signature(b.globalAudit.replace(/\bexample\b/,"theorem global_import"),"global_import"),p=U.signature(b.parent,"global_not_nine_fifteen_seventeen_ten_profiles");
 ok("local","full9 domain",l.names.join(",")==="e,L,i,he,hRoom,hcE,hLow,hAt,hGuard");
 ok("local","whole imported audit type",n(l.source_type)===n(la.source_type));
 has("local","localAudit","nongrowing_fourteen_next_high e L i he hRoom hcE hLow hAt hGuard","all9 audit operands");
 const a=U.signature(b.localSource,"high_after_one");
 ok("local","scalar full10",a.names.join(",")==="x,a,y,b,hx,ha,hb,hPrevious,hNext,hImage");
 ok("local","scalar conclusion14",n(a.returnType)==="14 ≤ x");
 for(const[name,names]of [["carry_bounded","q,L,hq"],["folded_emission_no_overflow","q,L,i,hi,hs,hc"],["folded_carry_transition","q,L,i,hi,hs"],["admissible_next","q,L,ha"]]){
 const s=U.signature(b.foundation,name);ok("local","provider "+name,s.names.join(",")===names,{type:s.source_type});}
 has("local","localSource","simpa only [q, nextWidth, hcE, if_true] using NormalizationBridge.admissible_next e L he","Q admissibility derived with same width");
 has("local","localSource","rw [hLowE, hLowQ, Nat.zero_add, Nat.zero_add] at hGuard unfold DoubleLowGuard at hGuard omega","guard14 with two zero ordinary carries");
 has("local","localSource","have hEBit := carry_bounded e L he.2.2.1 (L - (i + 1)) (Nat.sub_le _ _)","E following reflected bit bounded");
 has("local","localSource","have hQBit := carry_bounded q L hq.2.2.1 (L - (i + 1)) (Nat.sub_le _ _)","Q following reflected bit bounded");
 has("local","localSource","rw [hIndex, hAt, hLowE, hPorts.1] at hEmit","same physical image at fourteen");
 has("local","localSource","have hQAt : q i = 9 := by simpa using hEmit","image9 exact");
 has("local","localSource","rw [hQAt, hLowQ]","next Q lower0");
 has("local","localSource","folded_carry_transition e L (i + 1) hRoom he.2.2.2.1","E reflected next transition inside width");
 has("local","localSource","folded_carry_transition q L (i + 1) hRoom hq.2.2.2.1","Q reflected next transition inside width");
 has("local","localSource","rw [hAfterIndex, hELow] at hEmitNext","following image retains ordinary inlet1");
 has("local","localSource","hEBack.symm hQBack.symm hEmitNext","all scalar physical equalities supplied");
 has("local","localSource","have hLower : 9 ≤ x := by omega","floor window excludes x<=8");
 has("local","localSource","have hA : a = 1 := by omega rw [hNine, hA] at hImage have hY : y = 0 := by simpa using hImage","nine case forces image0");
 has("local","localSource","have hLinear : y + 20 = 2 * x + 1 + a := by omega","non-nine linear image");
 has("local","localSource","have hYLower : 9 ≤ y := by omega","next reflected floor gives y>=9");

 ok("global","full8 original domain",g.names.join(",")==="t,ell,W,d,e,g,hCommon,hK3");
 ok("global","whole parent retained",n(g.returnType).startsWith(n(p.returnType)+" ∧ "));
 ok("global","whole imported original audit",n(g.source_type)===n(ga.source_type));
 has("global","globalAudit","global_not_nine_fifteen_sixteen_next_high t ell W d e g hCommon hK3","all8 audit operands");
 has("global","globalSource","global_not_nine_fifteen_seventeen_ten_profiles t ell W d e g hCommon hK3","whole parent called at identical original operands");
 has("global","globalSource","refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, ?_⟩","same witnesses and all7 parent branches returned");
 has("global","globalSource","intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen","new branch exact8 antecedents");
 has("global","globalSource","have hFuture := hFutureBranch hEleven hcU hcT hcR hTwo hFifteen hThird","future uses same original branch");
 has("global","globalSource","have hAt : columnSum e ell 3 = 14 := by omega","actual fourteen derived");
 has("global","globalSource","simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]","width from same3 nongrowth steps");
 has("global","globalSource","hfull.previous.original.entry.incoming_width","actual incoming width");
 has("global","globalSource","hfull.previous.original.entry.full.profiled","selected profiled field path");
 has("global","globalSource","NormalizationBridge.canonical_admissible (orbit 196 (t - 3 + 1)) e ell hProfiled.run.start","actual canonical E admissibility");
 has("global","globalSource","(hProfiled.run.literal_carries t ell 3 d e).1","actual E nongrowth");
 has("global","globalSource","have hProfile3 := hProfiled.three (by rfl) 3 (by omega)","literal actual profile at3");
 has("global","globalSource","have hIndex : ell - 1 - 3 = ell - (3 + 1) := by omega","guard uses following reflected4");
 has("global","globalSource","simpa only [hAt, hIndex] using hProfile3.1","actual guard transported without extra premise");
 has("global","globalSource","nongrowing_fourteen_next_high (columnSum e ell) ell 3 hAdmE (by omega) hCE ⟨hELow, hQLow⟩ hAt hGuard","full9 local applied to actual E");
 for(const k of ["localSource","globalSource","localAudit","globalAudit"])
   ok("hygiene",k+" no proof holes or new axioms",!/\b(sorry|admit|axiom|native_decide)\b/.test(b[k]));
 const findings=[
 {topic:"physical scalar",status:"source_review",detail:"Reflected floors impose9<=x<=18. x9 forcesa1 and physical image0, contradicting the next reflected floor. Atx>=10, residues givey+20=2x+1+a andy>=9, hencex>=14. No enumeration is needed."},
 {topic:"literal guard",status:"source_review",detail:"At coefficient14 with both ordinary carries0, each reflected port is a bit. The DoubleLowGuard14 alternatives force both ports1."},
 {topic:"width and image",status:"source_review",detail:"E is nongrowing, so Q is admissible at the same L. E_i14 and ports ordinary0/reflected1 give Q_i9 and next ordinary carries1/0. Next reflected transitions and the E image provide exactly the scalar premises."},
 {topic:"arbitrary index",status:"source_review",detail:"i+1<L makes both current and following columns valid; natural subtractions are explicitly normalized. No symmetry beyond Admissible or original-orbit assertion is introduced."},
 {topic:"original composition",status:"source_review",detail:"The full8 original input is unchanged. The whole prior conclusion, p,L and all parent branches are returned; the new G3sixteen arm alone receives SixteenNextHigh."},
 {topic:"actual future guard",status:"source_review",detail:"EarlierHistory and3 nongrowing steps identify W=L; incoming_width gives ell=L+1. The canonical actual E and its terminal0 come from the retained profiled run. Its literal guard3 is used, with reflection ell-4."},
 {topic:"exact future coefficient",status:"source_review",detail:"ElevenFuture supplies E3+2=G3 and E/Q lower3zero. G3sixteen therefore gives E3fourteen without introducing an unproved premise."},
 {topic:"native qualification",status:"uncompiled",detail:"This is a frozen source/API review of first sources. No Lean invocation, imported-object replay, kernel acceptance or global contradiction is claimed."}
 ];
 return{schema:"p196-frozen-source-review-v1",status:checks.every(c=>c.pass)?"SOURCE_REVIEW_PASS_UNCOMPILED":"SOURCE_REVIEW_FAILURE_UNCOMPILED",checks,findings,summary:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,findings:findings.length,sourceEdits:0,auditEdits:0,nativeInvocations:0,globalClosures:0},sourcePins:input.pins};
};