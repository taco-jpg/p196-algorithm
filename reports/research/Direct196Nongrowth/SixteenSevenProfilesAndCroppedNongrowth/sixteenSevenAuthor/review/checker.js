return function check(input,H,U){
 const checks=[],n=s=>s.replace(/\s+/g," ").trim(),b=input.bodies;
 const ok=(scope,name,pass,evidence)=>checks.push({scope,name,pass:!!pass,evidence});
 const has=(scope,key,s,name)=>ok(scope,name,n(b[key]).includes(n(s)),{file:key,fragment:s});
 for(const[k,s]of Object.entries(b))ok("binding","exact "+k,JSON.stringify(H.textPin(s))===JSON.stringify(input.pins[k]),input.pins[k]);
 const c=U.signature(b.coreSource,"growing_sixteen_fourth_profiles"),s=U.signature(b.coreSource,"profiles_of_physical_columns");
 const ca=U.signature(b.coreAudit.replace(/\bexample\b/,"theorem audit_core"),"audit_core");
 const g=U.signature(b.globalSource,"global_not_nine_fifteen_sixteen_fourth_profiles"),ga=U.signature(b.globalAudit.replace(/\bexample\b/,"theorem audit_global"),"audit_global");
 const p=U.signature(b.parent,"global_not_nine_fifteen_sixteen_next_high");
 ok("core","full18",c.names.join(",")==="u,v,r,L,hu,hv,hr,hRoom,hUNg,hVNg,hRNg,hUV,hVR,hLow,hReflected,hGrowG,hPrefixG,hHigh");
 ok("core","allNat scalar full24",s.names.join(",")==="x,v,r,g,e,a,b,c,d,f,hx,ha,hb,hc,hd,hUBack,hVBack,hRBack,hUV,hVR,hRG,hGBack,hGE,hHigh");
 ok("core","whole imported full18 audit",n(c.source_type)===n(ca.source_type));
 has("core","coreAudit","growing_sixteen_fourth_profiles u v r L hu hv hr hRoom hUNg hVNg hRNg hUV hVR hLow hReflected hGrowG hPrefixG hHigh","all18 imported audit operands");
 ok("core","Foundation-only import",b.coreSource.match(/^import /gm).length===1&&b.coreSource.startsWith("import P196.Foundations.LychrelDigitSums"));
 ok("core","seven literal tuple rows",(b.coreSource.match(/\[u,v,r,g,e,ua,va,ra,gn,gb,un,vn,rn\] = \[/g)||[]).length===7);
 const explored=JSON.parse(b.exploration);
 ok("finite_binding","one saved new exploration retained",explored.status==="FINITE_EXPLORATION_NOT_PROOF"&&explored.cases===14&&explored.rows.length===14);
 for(let j=0;j<input.rows.length;j++){
 const row=input.rows[j];
 has("core","coreSource","["+row.join(",")+"]","literal tuple"+j);
 const matches=explored.rows.filter(x=>JSON.stringify([x.x,x.v,x.r,x.g,x.e,x.a,x.b,x.c,x.gLower,x.f,...x.lower])===JSON.stringify(row));
 ok("finite_binding","following G bit stays free in tuple"+j,matches.length===2&&matches.some(x=>x.d===0)&&matches.some(x=>x.d===1));
 }
 has("scalar","coreSource","have hXCases : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 9 := by omega","Nat x alternatives are proved inLean");
 has("scalar","coreSource","(hUBack : (x + a) / 10 = 0) (hVBack : (v + b) / 10 = 1) (hRBack : (r + c) / 10 = 0)","reflected010 floor equations retained");
 has("scalar","coreSource","(hUV : v = (x + 1) % 10 + (x + a) % 10) (hVR : r = v % 10 + (v + b) % 10) (hRG : g = r % 10 + (r + c) % 10)","three nongrowing physical images");
 has("scalar","coreSource","(hGBack : f = (g + d) / 10) (hGE : e = (g + 1) % 10 + (16 + f) % 10)","following G floor and shifted growing image");
 has("scalar","coreSource","(hHigh : 14 ≤ e)","only previously derived future lower bound");
 has("scalar","coreSource","all_goals simp only [FourthProfiles, List.cons.injEq, and_true] all_goals omega","allNat branch proof not finite-decide substitution");

 for(const[name,names]of [["admissible_next","q,L,ha"],["carry_bounded","q,L,hq"],["folded_carry_transition","q,L,i,hi,hs"],["folded_emission_no_overflow","q,L,i,hi,hs,hc"],["folded_emission_overflow","q,L,i,hi,hc"],["next_column_overflow_interior","q,L,i,hi0,hi,hs,hc"]]){
 const z=U.signature(b.foundation,name);ok("API",name,z.names.join(",")===names,{type:z.source_type});}
 has("physical","coreSource","NormalizationBridge.admissible_next r L hr","G admissibility from actual R");
 has("physical","coreSource","rw [hG3, hGLow3]","G lower4 from exactprefix");
 for(const[q,h]of [["u","hu"],["v","hv"],["r","hr"],["g","hg"]])
   has("physical","coreSource","folded_carry_transition "+q+" L 4 hRoom "+h+".2.2.2.1","reflected transition "+q);
 has("physical","coreSource","have hIndex : L - 1 - 4 = L - 5 := by omega","following reflected5 arithmetic");
 has("physical","coreSource","rw [hIndex, hReflected.1] at hUBack rw [hIndex, hReflected.2.1] at hVBack rw [hIndex, hReflected.2.2] at hRBack","three literal reflectedports010");
 has("physical","coreSource","have hSym : g (L - 4) = g 3 := by simpa only [hMirrorIndex] using hg.2.2.2.1 (L - 4) hMirrorIn","growingimage reflection selects previouscolumn3");
 has("physical","coreSource","simp only [extended, hMirrorIn, if_true, output, hSym, hGLow4, hG3] at hGEImage","growing image normalization");
 has("physical","coreSource","hUBack.symm hVBack.symm hRBack.symm hUVImage hVRImage hRGImage hGBack hGEImage hHigh","scalar receives allthree reversed floors andphysicalimages");
 has("physical","coreSource","rw [← hUNext, ← hVNext, ← hRNext, ← hGNext] at hProfiles","all four scalar nextcarriesturn into physical carries");
 has("physical","coreSource","have hGBack3 : carry g (L - 3) = 1 := by omega","G16 forces previousreflected1");
 has("physical","coreSource","have hWidthIndex : L - 4 + 1 = L - 3 := by omega","growingbalance reflectedindex normalization");
 has("physical","coreSource","rw [hWidthIndex, hGBack3, hG3, hGLow4] at hBalance","exact growingbalance constant17");

 ok("global","full8 unchanged domain",g.names.join(",")==="t,ell,W,d,e,g,hCommon,hK3");
 ok("global","whole parent retained",n(g.returnType).startsWith(n(p.returnType)+" ∧ "));
 ok("global","whole imported full8 audit",n(g.source_type)===n(ga.source_type));
 has("global","globalAudit","global_not_nine_fifteen_sixteen_fourth_profiles t ell W d e g hCommon hK3","all8 auditoperands");
 has("global","globalSource","global_not_nine_fifteen_sixteen_next_high t ell W d e g hCommon hK3","exactparent call");
 has("global","globalSource","refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, ?_⟩","SAMEp,L allparentbranchesreturned");
 has("global","globalSource","(hSixteenBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen).2.2.2.2.2","actualfuturehighfromparent");
 has("global","globalSource","carry (T u L) (L - 4) = 1 ∧ carry (R u L) (L - 4) = 0","new branch has reflected010 not011");
 has("global","globalSource","have hG16 : Q u L 3 = 16 := hSixteen","exactG3sixteen");
 const f1="have hCT : carry (nextColumns u L) L = 0 := hcT",f2="rcases hK3 with";
 const gStart=b.globalSource.indexOf(f1),gEnd=b.globalSource.indexOf(f2,gStart);
 const tStart=b.tenTransport.indexOf(f1),tEnd=b.tenTransport.indexOf(f2,tStart);
 ok("reuse","same boundedQmap/width fragment",gStart>=0&&tStart>=0&&n(b.globalSource.slice(gStart,gEnd))===n(b.tenTransport.slice(tStart,tEnd)));
 for(const frag of ["carry_congr_upto (Q u L) (columnSum g W) L hQMap L","extended_congr_upto (Q u L) (columnSum g W) L hQMap i","extended_congr_upto (Q u L) (columnSum g W) L hQMap (L + 1 - 1 - i)","hfull.previous.original.entry.incoming_columns i hi"])
   has("global","globalSource",frag,"bounded actual transport "+frag);
 has("global","globalSource","have hHigh : 14 ≤ nextColumns (Q u L) L 4 := by rw [hEMap 4 (by omega)] exact hHighActual","actualE hightransported atvalid4");
 has("global","globalSource","u (T u L) (R u L) L hu hT hR (by omega) hcU hcT hcR rfl rfl hLow hReflected hGrowG hPrefixG hHigh","all18 coreoperands atSAMEu,L");
 has("global","globalSource","exact ⟨hSeven, hEMap⟩","sevenprofilesandwholeboundedmapreturned");
 for(const k of ["coreSource","coreAudit","globalSource","globalAudit"])
   ok("hygiene",k+" noholes",!/\b(sorry|admit|axiom|native_decide)\b/.test(b[k]));
 const findings=[
 {topic:"allNat coverage",status:"source_review",detail:"The scalar24 uses exact decimal floors and residues, not a finite-range hypothesis replacing them. U reflected0 implies x<=9. For x<=8, v=2x+1+a; V reflected1 and R reflected0 restrict x to4,5,6. The x9 phase is retained."},
 {topic:"x4 andx9",status:"source_review",detail:"Both surviving phases havea0,b1,c0,v9,r9,g18,e16; ordinary U next is0 forx4 and1 forx9. The tuple distinguishes these phases."},
 {topic:"x5",status:"source_review",detail:"The retained phases are a0/b1/c1 withv11,r3,g7,e14, and a1/b0/c0 withv12,r4,g8,e15. Their G next/reflected ports areboth0."},
 {topic:"x6",status:"source_review",detail:"The three retained phases allhavea1,v14: b0/c0 givesr8,g16,e14; b0/c1 givesr8,g17,e15; b1/c0 givesr9,g18,e16. G next/reflected ports areboth1."},
 {topic:"free followingGcarry",status:"source_review",detail:"The following G reflected bit d stays bounded but unselected. The seven tuple definitions do not contain d. Each saved exploratory tuple had both d choices; this check does not replace the Lean allNat proof."},
 {topic:"growingoffset",status:"source_review",detail:"G growth changes the reflected output index toL-4, whose symmetric coefficient isG3=16. LowerG4one yields E4=(G4+1)%10+(16+backG4)%10, with exact balance E4+10*(lowerG5+1)=G4+17+backG4."},
 {topic:"actualcomposition",status:"source_review",detail:"The original full8 caller and all parentbranches/witnesses remain unchanged. ParentactualE4high is transported through the retained same-width bounded Q/G map and actual growing successor; no arbitrary original tails are equated."},
 {topic:"nativequalification",status:"uncompiled",detail:"First sources and audits are frozen unchanged. Omega elaboration, imported audit execution and kernel acceptance remain pending. New finite exploration and source checks are not counted as native proofs."}
 ];
 return{schema:"p196-root370-sixteen-seven-source-author-review-v1",status:checks.every(x=>x.pass)?"SOURCE_REVIEW_PASS_UNCOMPILED":"SOURCE_REVIEW_FAILURE_UNCOMPILED",checks,findings,summary:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,findings:findings.length,sourceEdits:0,auditEdits:0,nativeInvocations:0,oldClassifierReplays:0,globalClosures:0},sourcePins:input.pins};
};