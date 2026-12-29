function checkFourthBoundPeer(I,U){
 const F=Object.fromEntries(I.files.map(x=>[x.key,x])),S=F.FourthBoundRepairedSource.body,O=F.FourthBoundSource.body,A=F.FourthBoundAudit.body;
 const results=[];function group(name,pass,detail){results.push({name,pass:!!pass,detail});}
 function norm(s){return s.replace(/\s/g,"");}
 function hdr(s,n){const a=s.indexOf("theorem "+n+"\n"),b=s.indexOf(" := by\n",a);if(a<0||b<0)throw Error("theorem header missing "+n);return s.slice(a,b);}
 function ps(h){return h.slice(h.indexOf("\n"),h.lastIndexOf(") :\n")+1);}
 function arity(h){return [...ps(h).matchAll(/\(([^():]+)\s*:/g)].reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);}
 const all=[...I.files,...I.api_evidence];
 group("whole_input_identity",all.every(x=>{const v=U.rawIdentity(U.utf8Encode(x.body));return v.computed_git_blob===x.record.computed_git_blob&&v.sha256===x.record.sha256&&v.bytes===x.record.bytes&&(!x.reported_git_blob||x.reported_git_blob===v.computed_git_blob);}),all.length+" whole bodies");
 const names=["one_six_four_fourth_lower_bound","actual196_one_six_four_fourth_lower_bound"],expect=[7,9];
 const audits=[...A.matchAll(/example([\s\S]*?) :=\n  (\w+)/g)];
 const heads=names.map(n=>hdr(S,n));
 group("full7_full9_audit_contracts",heads.every((h,i)=>arity(h)===expect[i]&&norm(h.replace("theorem "+names[i],""))===norm(audits[i][1])&&audits[i][2]===names[i]),heads.map((h,i)=>({name:names[i],arity:arity(h)})));
 const p="theorem one_six_four_fourth_lower_bound\n";
 group("public_source_unchanged",S.slice(S.indexOf(p))===O.slice(O.indexOf(p)), "Both public complete bodies and declarations byte-identical to original.");
 function outsideWidth(s){const a=s.indexOf("private theorem width_four"),b=s.indexOf("\nprivate theorem two_lt",a);if(a<0||b<0)throw Error("private region");return s.slice(0,a)+s.slice(b);}
 group("only_private_width_repair",outsideWidth(S)===outsideWidth(O)&&S.includes("by_cases hFour : 4 ≤ L")&&!/\bby_contra\b/.test(S),"Only the private width_four proof differs.");
 const init=I.api_evidence.find(x=>x.key==="Lean419InitTactics"),bat=I.api_evidence.find(x=>x.key==="Batteries419InitTactics");
 group("original_api_defect_retained",/\bby_contra\b/.test(O)&&!/\bby_contra\b/.test(init.body)&&bat.body.includes('macro (name := byContra) tk:"by_contra"')&&F.FourthBoundRepair.body.includes("STATIC_SOURCE_API_DEFECT_NOT_NATIVE_ERROR"),"Original source rejected statically; selected by_cases repair avoids the unavailable Batteries macro.");
 const physical=F.FourthBoundDependencyPhysical.body,canonical=F.FourthBoundDependencyCanonical.body;
 group("exact_provider_calls",physical.includes("theorem one_six_four_predecessor")&&canonical.includes("theorem actual196_one_six_four_two_predecessors")&&S.includes("one_six_four_predecessor q L ha hL h0 h1 h2")&&S.includes("actual196_one_six_four_two_predecessors t L p ht hp hL h0 h1 h2")&&S.includes("folded_delay_update q L 2 (two_lt L hL4) ha.2.2.2.1")&&S.includes("folded_emission_overflow q L 3 (three_lt L hL4) hc"),{physical_full_arity:7,canonical_full_arity:9,delay_index:2,emission_index:3});
 group("same_row_boundary_transport",S.includes("simpa only [hEq] using ha.2.2.2.1 0 ha.1")&&S.includes("extended q L (L - 3) = 9")&&S.includes("Nat.reduceAdd, two_sub L, hQ2, hB3, Nat.add_zero")&&S.includes("hPhysicalQ.2.1.trans hLK.symm")&&S.includes("rw [← hMapQ 3 hi3]")&&S.includes("Nat.lt_of_lt_of_le (by decide : 3 < 5) hL5"),"Width3 contradiction uses symmetry; delayed indexL-3 and active index3 transfer retain the SAME predecessor and p.");
 const publicSource=S.slice(S.indexOf(p));
 group("small_proof_surface",!/\b(omega|simp_all)\b/.test(publicSource)&&(S.match(/^private theorem /gm)||[]).length===6&&S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"),{private_helpers:6,public_omega_calls:0,public_constant_decide_calls:(publicSource.match(/\bdecide\b/g)||[]).length});
 const stripped=(S+"\n"+A).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 group("admission_and_import_safety",!/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(stripped)&&S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.Earlier000OneSixFourIncoming\nimport P196.Direct196Nongrowth.Earlier000OneSixFourActual196",{native_invocations:0,source_edits_by_reviewer:0});
 return{schema:"p196-independent-source-check-result-v1",selected_source:I.selected_source,selected_audit:I.selected_audit,native_invocations:0,first_comparison_invocation:true,results,passed:results.filter(x=>x.pass).length,total:results.length,pass:results.every(x=>x.pass)};
}