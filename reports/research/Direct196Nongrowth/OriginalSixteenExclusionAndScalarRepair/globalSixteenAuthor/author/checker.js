function check(I){
 const {H,U}=new Function(I.engine+"return{H,U};")(),checks=[];
 function ok(name,p){checks.push({name,pass:!!p});if(!p)throw Error(name);}
 for(const[k,d]of Object.entries(I.dependencies))ok("exact dependency "+k,H.textPin(d.raw).git_blob===d.sha);
 const s=I.source,a=I.audit,helper=U.signature(s,"actual_three_zero_fifteen"),global=U.signature(s,"global_not_nine_three_zero_fifteen");
 ok("source exact",H.textPin(s).git_blob==="d36af1f4547e8e8ebc3119ae011443a30b433e1d");
 ok("audit exact",H.textPin(a).git_blob==="6d514464ffdacc4aeb5405fe9758cc607e718153");
 ok("helper full8",helper.names.join(" ")==="t p L hp hL hUNg hVNg hPrefix");
 ok("global original full8",global.names.join(" ")==="t ell W d e g hCommon hK3");
 const parent=U.signature(I.dependencies.EarlierHistory.raw,"global_not_nine_earlier_history");
 ok("all original caller groups unchanged",JSON.stringify(global.groups)===JSON.stringify(parent.groups));
 ok("complete retained head",global.returnType.includes("ExistingHeadRefinement t ell W d e g ∧"));
 ok("SAME earlier existential and whole history",global.returnType.includes("∃ (p : Nat → Nat) (L : Nat),\n      EarlierHistory t W g p L ∧"));
 ok("new arm stays an output implication",global.returnType.includes("columnSum g W 0 = 11 →")&&global.returnType.includes("columnSum g W 1 = 2 →"));
 ok("three original nongrowth implications retained",["carry (columnSum p L) L = 0 →","carry (T (columnSum p L) L) L = 0 →","carry (R (columnSum p L) L) L = 0 →"].every(x=>global.returnType.includes(x)));
 ok("same parent application",s.includes("global_not_nine_earlier_history t ell W d e g hCommon hK3"));
 ok("same parent witnesses retained",s.includes("obtain ⟨hHead,p,L,hHistory⟩")&&s.includes("refine ⟨hHead,p,L,hHistory,?_⟩"));
 ok("earlier canonical clock unchanged",s.includes("actual_three_zero_fifteen (t - 6) p L hHistory.1"));
 ok("existing width supplies room",s.includes("(by have hw := hHistory.2.1; omega) hCU hCV hThree"));
 ok("same original zero-arm projection",s.includes("hHistory.2.2.2.2.2.2.2")&&s.includes("(hZero hG0 hCU hCV hCR).2.1 hG1"));
 ok("full15 row literal",s.includes("u 2 = 15 ∧ T u L 2 = 11 ∧ R u L 2 = 3 ∧ Q u L 2 = 7")&&s.includes("carry u (L - 3) = 1 ∧ carry (T u L) (L - 3) = 0"));
 ok("both original cases inspected",s.includes("rcases hRows with hFifteen | hSixteen")&&s.includes("· exact hFifteen")&&s.includes("⟨hU16,hV13,hR7,hG16,hUBack,hVBack,hRBack⟩"));
 ok("canonical admissible exact",s.includes("canonical_admissible (orbit 196 t) p L hp"));
 ok("first next admissibility",s.includes("simpa only [T, nextWidth, hCU, if_true] using\n      NormalizationBridge.admissible_next u L hu"));
 ok("second next admissibility",s.includes("simpa only [R, nextWidth, hCV, if_true] using\n      NormalizationBridge.admissible_next (T u L) L hv"));
 ok("literal third-column lowU",s.includes("change (u 2 + carry u 2) / 10 = 1")&&s.includes("change u 2 = 16 at hU16"));
 ok("literal third-column lowV",s.includes("change (T u L 2 + carry (T u L) 2) / 10 = 1")&&s.includes("change T u L 2 = 13 at hV13"));
 ok("minimum same rows and same index",s.includes("u (T u L) (R u L) L 3 hu hv hr (by omega) hCU hCV\n        rfl rfl ⟨hULow,hVLow⟩ ⟨hUBack,hRBack⟩"));
 ok("actual upper same canonical row",s.includes("t p L hp hNumericPrefix"));
 ok("prefix width and three values retained",s.includes("⟨by omega,hU0,hU1,hU16⟩"));
 const min=U.signature(I.dependencies.Minimum.raw,"nongrowing_one_one_reflected_ends_minimum");
 const upper=U.signature(I.dependencies.IncomingActual.raw,"actual196_one_seven_sixteen_fourth_bound");
 ok("actual supplier full5",upper.names.length===5&&upper.returnType.replace(/\s/g,"")==="columnSumdL3≤9");
 ok("minimum supplier full15",min.names.length===15&&min.returnType==="10 ≤ u i");
 for(const e of I.endpoints)ok(e.name+" full imported audit",a.includes("example "+e.type+" :=")&&a.includes("  "+e.name+" "+e.arguments.join(" ")));
 ok("no holes/custom axioms",!/(?:^|\s)(?:sorry|admit|axiom)(?:\s|$)/m.test(s));
 ok("no new selected-seed assumption",!helper.source_type.includes("SeedSelected")&&!global.source_type.includes("SeedSelected"));
 return{schema:"root370-global-u16-exclusion-author-report-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,passed:checks.length,failures:0,source:H.textPin(s),audit:H.textPin(a),mathematicalReview:I.mathematicalReview,native:0,oldSuiteReplay:0};
}
