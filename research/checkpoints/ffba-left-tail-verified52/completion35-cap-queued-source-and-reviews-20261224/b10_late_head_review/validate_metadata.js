
function validateMetadata(I,H) {
 const C=[];const ck=(name,pass)=>C.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const O=I.original_packet,S=I.current_source,A=O["RootEightPhaseTenTwoSevenLateHead.lean"];
 const M=JSON.parse(O["manifest.json"]),D=JSON.parse(O["dependency_bindings.json"]);
 ck("original_packet_count",Object.keys(O).length===14&&M.files.length===13);
 for(const r of M.files){ck("original_sha:"+r.path,H.sha256(O[r.path])===r.sha256);ck("original_bytes:"+r.path,H.utf8(O[r.path]).length===r.bytes);}
 ck("original_source_pin",H.sha256(A)==="20b106adca0fe1f7ab7fadfddfa4a06cab2485a65baf88fda06eef1ef473ee8b");
 ck("current_source_pin",H.sha256(S)==="ca42c7cc6cfae58060895e9507d79709cdb638d27b1a32c7aa0b66c0fc3407c2"&&H.utf8(S).length===11308);
 const edits=[
 ["      rw [aligned_cons,hf]\n      rfl","      simp only [aligned_cons,hf,R,Nat.reduceAdd,Nat.reduceDiv]"],
 ["      rw [List.reverse_cons,exit_append,hRc]\n      rfl","      simp only [List.reverse_cons,exit_append,hRc,exitCarry,Nat.reduceAdd,Nat.reduceDiv]"],
 ["            rw [List.reverse_cons,exit_append,hwr]\n            rfl","            simp only [List.reverse_cons,exit_append,hwr,exitCarry,Nat.reduceAdd,Nat.reduceDiv]"],
 ["      simp only [hRc,Nat.reduceDiv,Nat.add_zero,Nat.zero_add,Nat.reduceMod] at hh","      simp only [h7r,Nat.reduceDiv,Nat.add_zero,Nat.zero_add,Nat.reduceMod] at hh"]];
 let X=A;for(let n=0;n<edits.length;n++){const [a,b]=edits[n];ck("one_exact_delta_site_"+n,X.split(a).length===2&&S.split(b).length===2);X=X.replace(a,b);}ck("full_forward_delta",X===S);
 X=S;for(const[a,b]of[...edits].reverse())X=X.replace(b,a);ck("full_inverse_delta",X===A);
 const old=H.inspectLeanSource(A),now=H.inspectLeanSource(S);
 const hdr=x=>Object.fromEntries(Object.entries(x.declarations).map(([k,v])=>[k,v.header]));
 ck("three_headers_identical",eq(hdr(old),hdr(now))&&Object.keys(now.declarations).length===3);
 ck("imports_identical",eq(old.imports,now.imports)&&eq(D.direct_imports,now.imports));
 ck("two_audits_identical",eq(old.audits,now.audits)&&now.audits.length===2);
 ck("options_identical",eq(A.match(/^set_option .*$/gm),S.match(/^set_option .*$/gm)));
 const q="UniformCapLeftTailDynamics.returning_phase10_two_seven_late_source_heads";
 ck("physical_suffix_identical",A.slice(old.declarations[q].start)===S.slice(now.declarations[q].start));
 ck("deletion_only_history_pin",H.sha256(I.deletion_only_source)==="b4c8b899ce938d773a5d7e0b1ed74615758d503b4ed8e3167c8ca977eb70c072");
 ck("deletion_only_unselected",I.current_manifest.deletion_only_successor_status==="HISTORICAL_UNSELECTED_REVIEWER_TACTIC_RISK_NOT_A_PROVEN_FAILURE");
 ck("no_own_failure_claim",I.current_manifest.own_compiler_failure_claimed===false);
 ck("exact501_core",H.sha256(I.core_text)==="794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77");
 const core=JSON.parse(I.core_text);
 ck("core_count",core.pairs.length===501);ck("eight_supports",D.accepted_support.length===8);
 for(const r of D.accepted_support){const a=core.pairs.find(x=>x.module===r.module);ck("accepted_source:"+r.module,!!a&&a.source_sha256===r.source_sha256&&H.sha256(O[r.path])===r.source_sha256);ck("accepted_object_imports:"+r.module,!!a&&a.object_sha256===r.object_sha256&&eq(a.imports,r.imports));}
 ck("new_module_not_accepted",!core.pairs.some(x=>x.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenLateHead"));
 ck("missing_definition_text_disclosed",D.physical_api_projection_basis.includes("three defining source texts")&&D.physical_api_projection_basis.includes("no reconstruction"));
 const P=H.inspectLeanSource(O["support/RootEightPhaseTwelveSixThirteenExclusion.lean"]).declarations;
 for(const r of I.private_api_contracts){ck("private_header:"+r.declaration,P[r.declaration].header===r.header&&H.sha256(r.header)===r.header_sha256);ck("private_exact_name:"+r.declaration,S.includes(String.fromCharCode(96)+r.declaration));}
 ck("second12_uses_b_cons_D",P["UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.second12"].header.includes("exitCarry (b::D).reverse 0"));
 const sec=S.slice(S.indexOf("    have hv7"),S.indexOf("    have hvthird"));
 ck("hv7_actual_carry_h7r",sec.includes("simp only [h7r,")&&!sec.includes("[hRc,"));
 ck("third12_hRc_unchanged",A.slice(A.indexOf("    have hvthird"),A.indexOf("    cases V"))===S.slice(S.indexOf("    have hvthird"),S.indexOf("    cases V")));
 const phys=O["support/RootEightPhaseTenTwoSevenPhysical.lean"],cons=O["support/RootEightPhaseFifteenHeadTenSecondPhysical.lean"];
 ck("twelve_source_fields",S.includes("⟨hA,hAne,hRword,hAr,hT,hTne,hThead,hTf,hTr,hTform,hrow11,hrow12full⟩")&&phys.includes("exitCarry T 1=1 ∧ exitCarry T.reverse 1=0 ∧ T=zeroShift A z ∧"));
 ck("same_B_selection_return",S.split("returning_phase10_two_early_branch_complete_sources Q h R z hz hrow10").length===2&&S.includes("refine ⟨B,htrace,?_⟩")&&S.includes("exact ⟨A,T,hsrc,hT2,hA12⟩"));
 ck("complete_phase12_cancellation",S.includes("List.append_cancel_right (hrow12.symm.trans hrow12full)"));
 ck("accepted_phase10_projection",phys.includes("obtain ⟨hR,h11,hS,hSf,hSr,h12,hU,h13,_⟩")&&S.includes("obtain ⟨_,_,_,_,_,h12,hP,_,_⟩"));
 ck("accepted_phase12_projection",cons.includes("obtain ⟨_,hrow13,_,_,_,hrow14⟩")&&S.includes("obtain ⟨_,hrow13,_,_,_,hrow14⟩"));
 ck("accepted_phase15_projection",cons.includes("rcases hends with ⟨_,hhead,_,hmap14,_,_⟩")&&cons.includes("rcases h16 with ⟨_,_,hrow15,_⟩")&&S.includes("rcases hends with ⟨_,_,_,hmap14,_,_⟩")&&S.includes("rcases h16 with ⟨_,_,hrow15,_⟩"));
 ck("full_phase14_terminal",S.includes("phase14Prefix W=(11::B)++[16]")&&S.includes("simpa only [hrow14,hrow15] using hmap14"));
 ck("actual_B_tail_reverse_one",S.includes("(hBtail : exitCarry B.tail.reverse 1=0)")&&S.includes("rcases htrace.2.1 with hr|hr"));
 ck("nil_boundaries_explicit",["| nil => simp at ht","| nil => simp at hv2","| nil => simp at hv7","simp only [List.tail_cons,List.headD_nil] at hvthird","have hBne : B.tail≠[]"].every(x=>S.includes(x)));
 ck("actual_tail_carries",["let c := exitCarry K.reverse 1","let e0 := exitCarry R.reverse 0","let d := exitCarry E.reverse 0","let e := exitCarry F.reverse 0"].every(x=>S.includes(x)));
 ck("whole_W_prefix",S.includes("have hWword : W=4::15::r::F")&&S.includes("aligned E (w/10) 0"));
 ck("zeroShift_nonempty",S.includes("zeroShift_head A z hAne")&&phys.includes("A≠[]"));
 ck("no_admission_or_executable_probe",!/\bsorry\b|\badmit\b|native_decide|#eval|run_tac|evalTactic/.test(S));
 return {schema:"p196-independent-source-review-data-checks/v1",status:C.every(x=>x.pass)?"PASS":"FAIL",check_count:C.length,checks:C,scope:"Text/hash/header/delta/API/projection checks only. No proof execution or numeric enumeration."};
}
