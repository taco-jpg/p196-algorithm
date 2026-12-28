return function check(input,H,U) {
 const checks=[];const ok=(scope,name,pass,evidence)=>checks.push({scope,name,pass:!!pass,evidence});
 const norm=s=>s.replace(/\s+/g," ").trim(),b=input.bodies;
 const has=(scope,key,fragment,name)=>ok(scope,name,norm(b[key]).includes(norm(fragment)),{file:key,fragment});
 for(const [k,s]of Object.entries(b))ok("binding","exact body "+k,JSON.stringify(H.textPin(s))===JSON.stringify(input.pins[k]),input.pins[k]);
 const ts=U.signature(b.tenSource,"growing_seventeen_fourth_profiles");
 const ta=U.signature(b.tenAudit.replace(/\bexample\b/,"theorem imported_ten"),"imported_ten");
 const gs=U.signature(b.globalSource,"global_not_nine_fifteen_seventeen_ten_profiles");
 const ga=U.signature(b.globalAudit.replace(/\bexample\b/,"theorem imported_global"),"imported_global");
 const ps=U.signature(b.parent,"global_not_nine_fifteen_seventeen_correlations");
 ok("peer","full18 unchanged domain",ts.names.join(",")==="u,v,r,L,hu,hv,hr,hRoom,hUNg,hVNg,hRNg,hUV,hVR,hLow,hReflected,hGrowG,hPrefixG,hGuard");
 ok("peer","whole imported full18 type",norm(ts.source_type)===norm(ta.source_type));
 has("peer","tenAudit","growing_seventeen_fourth_profiles u v r L hu hv hr hRoom hUNg hVNg hRNg hUV hVR hLow hReflected hGrowG hPrefixG hGuard","all18 audit arguments");
 const arities=[["foundation","carry_bounded",5],["foundation","column_equation",2],["foundation","output_bounded",2],["foundation","back_column_equation",5],["foundation","next_column_overflow_interior",7],["foundation","folded_carry_transition",5],["foundation","admissible_next",3],["local17","nongrowing_reflected_zero_one_one_high_exit",17],["core9","growing_seventeen_nine_future_guard_impossible",9],["prefix7","growing_eleven_two_seven_high_prefix",7],["double","double_guard_excludes_three",4]];
 for(const[k,n,a]of arities){const s=U.signature(b[k],n);ok("peer","provider arity "+n,s.names.length===a,{names:s.names,type:s.source_type});}
 has("peer","tenSource","simpa only [nextWidth, hRNg, if_true] using hNext","G admissibility uses actual R nongrowth");
 has("peer","tenSource","g L hAdmG (by omega) hGrowG hGPrefix hGSeventeen hNine hGuard","core9 exact growing and literal guard arguments");
 has("peer","tenSource","u v r L 4 hu hv hr hRoom hUNg hVNg hRNg hUV hVR hLow hReflected hNotNine","local17 SAME rows, index4 and current maps");
 has("peer","tenSource","g L hAdmG (by omega) hGrowG hGPrefix (by omega)","prefix7 supplied internally");
 has("peer","tenSource","have hE3 : e 3 = 15","E3 derived from seventeen");
 has("peer","tenSource","have hELow4 : carry e 4 = 1","actual lower E carry4 retained");
 has("peer","tenSource","have hGBack3 : carry g (L - 3) = 1 := by omega","G reflected3 from seventeen and bounded inner carry");
 has("peer","tenSource","e 4 + 10 * (carry g 5 + 1) = g 4 + 18 + carry g (L - 4)","exact growing fourth balance");
 has("peer","tenSource","lower_one_guard_excludes_eight_twelve_thirteen (e 4) (carry e ((L + 1) - 5)) (carry q 4 + carry q ((L + 1) - 5)) hGuard","following E/Q carries remain literal and free");
 has("peer","tenSource","hSmallG hGABit hLowLo hGBLo hGrowFinal","small G proof uses only following bit bound");
 has("peer","tenSource","hLargeG hGNBit hGBBit hLowHi hGBHi hGrowFinal","large G proof uses both floor upper windows");
 const low=U.signature(b.tenSource,"low_growing_value"),high=U.signature(b.tenSource,"high_growing_value");
 ok("peer","small all-Nat contract",norm(low.returnType)==="n = 0 ∧ b = 0 ∧ e = g + 8",low.source_type);
 ok("peer","large all-Nat contract",norm(high.returnType)==="n = 1 ∧ b = 1 ∧ e + 1 = g",high.source_type);
 const p0=b.tenSource.indexOf("private theorem profiles_of_three_balances"),p1=b.tenSource.indexOf("theorem growing_seventeen_fourth_profiles",p0);
 const proof=b.tenSource.slice(p0,p1),rx=/have hV : v = (\d+) :=[\s\S]*?have hR : r = (\d+) :=[\s\S]*?have hG : g = (\d+) :=/g;
 const leaves=[...proof.matchAll(rx)];ok("peer","sixteen explicit Lean leaves",leaves.length===16);
 const def=b.tenSource.slice(b.tenSource.indexOf("def FourthProfiles"),p0);
 const rows=[...def.matchAll(/= \[([0-9,]+)\]/g)].map(m=>m[1].split(",").map(Number));
 ok("peer","ten literal output rows",rows.length===10&&rows.every(r=>r.length===10));
 const leafEvidence=[];let accepted=0;
 for(let i=0;i<16;i++){
   const u=7+Math.floor(i/8),ua=Math.floor(i/4)%2,va=Math.floor(i/2)%2,ra=i%2;
   const v=2*u+1+ua,r=2*v+va-20,g=2*r+ra-20;
   const m=leaves[i],block=m?proof.slice(m.index,leaves[i+1]?.index??proof.length):"";
   ok("peer","literal affine leaf "+i,!!m&&Number(m[1])===v&&Number(m[2])===r&&Number(m[3])===g,{u,ua,va,ra,v,r,g});
   if(g===9){ok("peer","leaf "+i+" uses existing G9 contradiction",block.includes("False.elim (hNotNine hG)"));leafEvidence.push({i,u,ua,va,ra,v,r,g,reason:"existing G9 core"});continue;}
   const gn=g<=8?0:1,gb=gn,e=g<=8?g+8:g-1;
   const excluded={8:"hNotEight",12:"hNotTwelve",13:"hNotThirteen"}[e];
   if(excluded){ok("peer","leaf "+i+" uses exact E guard exclusion",block.includes("False.elim ("+excluded+" hE)"));leafEvidence.push({i,u,ua,va,ra,v,r,g,e,reason:excluded});}
   else{
     const row=[u,v,r,g,e,ua,va,ra,gn,gb];
     ok("peer","leaf "+i+" matches retained literal tuple",JSON.stringify(rows[accepted])===JSON.stringify(row),{row,tableIndex:accepted});
     ok("peer","leaf "+i+" exact E value",block.includes("have hE : e = "+e+" :="));
     accepted++;leafEvidence.push({i,row,reason:"retained"});
   }
 }
 ok("peer","exactly ten retained Lean leaves",accepted===10);
 ok("peer","literal declared conclusion retains all carries",norm(ts.returnType).includes("carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1")&&norm(ts.returnType).includes("(carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) (carry (nextColumns r L) 5) (carry (nextColumns r L) (L - 4))"));
 for(const k of ["tenSource","globalSource"]){const code=b[k].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ok(k==="tenSource"?"peer":"author","no sorry/admit/axiom/unsafe in "+k,!/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\s/m.test(code));}
 ok("author","full8 original domain",gs.names.join(",")==="t,ell,W,d,e,g,hCommon,hK3");
 ok("author","same full8 binder types",norm(gs.source_type.split("ExistingHeadRefinement")[0])===norm(ps.source_type.split("ExistingHeadRefinement")[0]));
 ok("author","entire literal parent return retained",norm(gs.returnType).startsWith(norm(ps.returnType)+" ∧ "));
 ok("author","whole imported global8 type",norm(gs.source_type)===norm(ga.source_type));
 has("author","globalAudit","global_not_nine_fifteen_seventeen_ten_profiles t ell W d e g hCommon hK3","all8 audit arguments");
 has("author","globalSource","global_not_nine_fifteen_seventeen_correlations t ell W d e g hCommon hK3","same original8 parent application");
 has("author","globalSource","obtain ⟨q, hdEq, hLEq, hrEq, hCorrelations, hSevenEight⟩ := hCorrelationBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSeventeen","SAME actual q obtained once");
 has("author","globalSource","exact ⟨q, hdEq, hLEq, hrEq, hCorrelations, hSevenEight, hTen, hEMap⟩","SAME actual q and all correlations returned");
 const d0=b.globalSource.indexOf("def SeventeenTenProfiles"),d1=b.globalSource.indexOf("\n\ntheorem",d0);
 const dtype=b.globalSource.slice(d0,d1).split(":=")[1];
 ok("author","full18 conclusion specialized without deletion",norm(dtype)===norm(ts.returnType.replace(/\bv\b/g,"(T u L)").replace(/\br\b/g,"(R u L)")));
 has("author","globalSource","growing_seventeen_fourth_profiles u (T u L) (R u L) L hu hT hR (by omega) hcU hcT hcR rfl rfl hLow hReflected hGrowG hPrefixG hGuard","all18 original-history supplier arguments");
 for(const n of ["carry_congr_upto","output_congr_upto","extended_congr_upto"]){const x=U.signature(b.foundation,n);ok("author","bounded provider "+n,x.names.join(",")==="q,r,L,h",{type:x.source_type});}
 has("author","globalSource","(carry_congr_upto (Q u L) (columnSum g W) L hQMap L (Nat.le_refl L)).trans hGrowActual","terminal carry included in bounded map");
 has("author","globalSource","extended_congr_upto (Q u L) (columnSum g W) L hQMap i","growing output exact extended coefficient i");
 has("author","globalSource","extended_congr_upto (Q u L) (columnSum g W) L hQMap (L + 1 - 1 - i)","growing output exact reflected coefficient");
 has("author","globalSource","apply (hNextG i).trans simpa only [hWL] using hfull.previous.original.entry.incoming_columns i hi","actual E map supplied only below ell");
 has("author","globalSource","have hWidthE : L + 1 = ell := by omega","actual growing width derived");
 has("author","globalSource","have hProfiled := hfull.previous.original.entry.full.profiled","exact existing clock hierarchy");
 has("author","globalSource","(hCarryMap ell (Nat.le_refl ell)).trans hCE","E nongrowth transported through terminal carry");
 has("author","globalSource","output_congr_upto a (columnSum e ell) ell hEMap (ell - 1 - i) hReflectedIndex","second row reflected output remains in bounds");
 has("author","globalSource","have hQCarryMap := carry_congr_upto (nextColumns a ell) (nextColumns (columnSum e ell) ell) ell hNextMap","second carries transported");
 has("author","globalSource","hCarryMap (ell - 5) (by omega), hQCarryMap 4 (by omega), hQCarryMap (ell - 5) (by omega)","both reflected guard carries retain exact positions");
 has("author","globalSource","simpa only [a, hWidthE] using hGuardA","literal full18 guard width matched");
 has("author","globalSource","hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, ?_","all prior branches returned unchanged");
 const findings={
 peer:[
 "Full18 domain retains all three nongrowth clocks, current maps, correlated lower100/reflected011 and literal growing G/E/Q guard; no future terminal assumption.",
 "Admissibility of G is derived from R and its nongrowth clock.",
 "Existing full9 excludes G4nine; existing full17 supplies U4seven/eight and three exact balances.",
 "Existing full7 gives E prefix24915; hence E lower4one. G lower4one and reflected3one are derived internally.",
 "For G4<=8 both G lower5 and reflected4 vanish; the exact growing equation gives E4=G4+8.",
 "For10<=G4 both bits equal one and E4+1=G4; the free reflected5 bit is bounded but not fixed.",
 "Literal E guard with lower4one excludes E4eight/twelve/thirteen.",
 "Sixteen written Lean leaves cover U4seven/eight and all three free following U/V/R reflected bits.",
 "Exactly ten literal tuple conclusions survive, retaining both following G fields and all free E/Q phases.",
 "Source/Audit exact type and provider bindings reviewed; no author checker or native scope replay."
 ],
 author:[
 "Original8 binders and entire bf783 parent conclusion are unchanged.",
 "The new conclusion retains the exact q from the preceding correlation branch, with same current digits, width and r.",
 "Canonical U and its two nongrowing successors supply full18 admissibility without new premises.",
 "The G3seventeen arm selects the existing reflected011 case while preserving all other parent branches.",
 "The bounded iterPairs map gives W=L, G prefix112717 and its terminal growth clock.",
 "extended_congr_upto transports the growing successor from finite input equality; no equality of arbitrary original tails is assumed.",
 "Actual E mapping remains bounded by ell. Its terminal carry and successor carries are transported at both low and reflected guard indices.",
 "The literal actual guard is converted using L+1=ell and supplies the full18 theorem.",
 "The complete full18 conclusion, ten tuples and bounded actual E map return alongside the SAME q correlations."
 ]};
 const counts=Object.fromEntries(["binding","peer","author"].map(s=>[s,checks.filter(c=>c.scope===s).length]));
 return {schema:"p196-root370-v93-ten-profile-combined-source-review",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"REVIEW_FINDING",counts,findings,checks,leafEvidence,sourceComparisons:1,sourceEdits:0,auditEdits:0,nativeInvocations:0,qualification:input.qualification};
};