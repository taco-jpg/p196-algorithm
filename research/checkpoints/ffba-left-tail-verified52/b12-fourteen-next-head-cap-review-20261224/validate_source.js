function f14ReviewStage1(i,H){
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass});
 const old=i.originalSource,s=i.currentSource,oi=H.inspectLeanSource(old),si=H.inspectLeanSource(s);
 c("original_source_sha",H.sha256(old)==="3328550639b390bff76b441a7106a5fef207bf6bc0402a4e01aa71de3f5e9c63");
 c("current_source_sha",H.sha256(s)==="43ab1598c1fee33970b2e9fc12db1b94a9cd2312508b5d278563ec7eff3d82b7");
 c("current_source_utf8",H.utf8(s).length===15101);
 const before="        by_contra hne\n        have hfirst : f+1<10 := by omega\n        rw [Nat.mod_eq_of_lt hfirst,Nat.mod_eq_of_lt hsmall] at hscalar\n        omega";
 const after="        by_cases heq : f=9\n        · exact heq\n        · have hfirst : f+1<10 := by omega\n          rw [Nat.mod_eq_of_lt hfirst,Nat.mod_eq_of_lt hsmall] at hscalar\n          omega";
 c("single_preflight_site",old.split(before).length===2&&s.split(after).length===2);
 c("full_source_exact_forward_delta",old.replace(before,after)===s);
 c("full_source_exact_inverse_delta",s.replace(after,before)===old);
 c("imports_exact",JSON.stringify(oi.imports)===JSON.stringify(si.imports));
 c("endpoint_audits_exact",JSON.stringify(oi.audits)===JSON.stringify(si.audits)&&si.audits.length===3);
 c("declaration_set_exact",JSON.stringify(Object.keys(oi.declarations))===JSON.stringify(Object.keys(si.declarations)));
 for(const [name,row]of Object.entries(oi.declarations))c("header_"+name,si.declarations[name].header===row.header);
 c("all_options_exact",JSON.stringify(old.split("\n").filter(l=>l.startsWith("set_option ")))===JSON.stringify(s.split("\n").filter(l=>l.startsWith("set_option "))));
 c("original_parent_exact",i.originalCommit.sha==="d2481351b7fbfe89080183c33b276b8d7ac48e76"&&i.originalCommit.tree.sha==="dcefa369523665e6e60c76afffffb6fb74128bef"&&i.originalCommit.parents.map(p=>p.sha).join()==="7beb1abb2f548dc08b654f4c9ff93602be0c2527");
 c("current_parent_exact",i.currentCommit.sha==="ca6a69adc45bc7f251bd337c23054b465eeabfaf"&&i.currentCommit.tree.sha==="40659a3185436319cdeee74d80db18865487452d"&&i.currentCommit.parents.map(p=>p.sha).join()==="d2481351b7fbfe89080183c33b276b8d7ac48e76");
 const manifest=JSON.parse(i.originalPacket["manifest.json"]);
 c("original_manifest_count",Object.keys(i.originalPacket).length===13&&manifest.file_count_including_manifest===13);
 for(const row of manifest.files){c("original_sha_"+row.path,H.sha256(i.originalPacket[row.path])===row.sha256);c("original_size_"+row.path,H.utf8(i.originalPacket[row.path]).length===row.bytes);}
 for(const row of i.originalReadbacks)c("original_readback_"+row.path,row.exact_size&&H.sha256(i.originalPacket[row.path])===row.sha256);
 for(const row of i.currentReadbacks){c("current_readback_"+row.path,row.size_exact&&H.sha256(i.currentPacket[row.path])===row.sha256);const tr=i.currentTree.tree.find(t=>t.path===row.path);c("current_tree_"+row.path,tr?.sha===row.git_blob&&tr?.size===row.utf8_bytes);}
 const correction=JSON.parse(i.currentPacket["correction.json"]);
 c("correction_unexecuted",correction.status==="UNEXECUTED_SOURCE_CORRECTION"&&correction.observed_native_failure===false&&correction.proof_executions===0);
 c("current_manifest_imports",JSON.stringify(JSON.parse(i.currentPacket["successor_manifest.json"]).imports)===JSON.stringify(si.imports));
 c("by_contra_removed",!/\bby_contra\b/.test(s));
 c("exact_lean_toolchain",i.toolchain==="leanprover/lean4:v4.19.0\n");
 c("core_tactic_evidence",i.initTactics.includes('syntax (name := falseOrByContra) "false_or_by_contra" : tactic')&&!/\bsyntax\b[^\n]*"by_contra"/.test(i.initTactics));
 return checks;
}

function f14ReviewStage2(i,H){
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass}),s=i.currentSource,si=H.inspectLeanSource(s),full=i.originalPacket["support/RootEightOpeningThirteenTwelveFourteenSevenFront.lean"],fi=H.inspectLeanSource(full);
 const parentHeader=fi.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_seven_opening"].header;
 const currentHeader=si.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_next_head"].header;
 const renamedParent=parentHeader.replace("returning_phase10_twelve_one_fourteen_seven_opening","returning_phase10_twelve_one_fourteen_next_head").replace(/ :=$/,"");
 const addition=" ∧\n          (F7.headD 0=14 → F7.tail≠[] ∧ F7.tail.headD 0=9 ∧\n            exitCarry F7.tail.tail.reverse 0=0) :=";
 c("complete157_header_prefix",currentHeader===renamedParent+addition);
 const ctor=JSON.parse(i.originalPacket["same_witness_constructor.json"]);
 const split=t=>t.replace(/\s+/g,"").split(",");
 const lastExact=t=>{const k=t.lastIndexOf("\n  exact ⟨U,a,A");return split(t.slice(k).match(/exact ⟨([\s\S]*?)⟩/)[1]);};
 c("old157_constructor",ctor.old.length===157&&JSON.stringify(lastExact(full))===JSON.stringify(ctor.old));
 c("new158_constructor",ctor.returned.length===158&&JSON.stringify(lastExact(s))===JSON.stringify(ctor.returned)&&JSON.stringify(ctor.returned.slice(0,157))===JSON.stringify(ctor.old)&&ctor.returned[157]==="hfourteen_next");
 const top=s.slice(si.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_next_head"].start);
 c("single_same_opening_obtain",JSON.stringify(split(top.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1]))===JSON.stringify(ctor.old)&&(top.match(/returning_phase10_twelve_one_fourteen_seven_opening/g)||[]).length===1);
 const late=s.slice(si.declarations["UniformCapLeftTailDynamics.same_physical_fourteen_next_head"].start,si.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_next_head"].start);
 c("full71_late_obtain",ctor.late.length===71&&JSON.stringify(split(late.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1]))===JSON.stringify(ctor.late));
 c("same_Q_R_V_B_call",late.includes("Q h R z hz hrow10 V B12 htrace"));
 c("same_F_proved_from_Q7",late.includes("have hid : F=F7 := by")&&late.includes("(fun W : List Nat => W.tail.tail.tail)")&&late.includes("(h7word.symm.trans hrow7)")&&late.includes("simpa only [hUword,List.tail_cons] using he"));
 c("same_actual_reverse_outlets",late.includes("exitCarry F.tail.reverse 0=0 ∧ exitCarry E.tail.reverse 0=0")&&late.includes("[ThirteenTwelveFourthHeads.SevenLinkedFronts] at hrows"));
 c("same_full_late_image",late.includes("E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8]")&&late.includes("simpa only [hl1] using hEfull"));
 const peel=i.originalPacket["support/RootEightOpeningThirteenTwelveFourteenPeel.lean"],pi=H.inspectLeanSource(peel),ph=pi.declarations["UniformCapLeftTailDynamics.OpeningThirteenTwelveFourteenPeel.phase6_fourteen_source_head"].header;
 c("private_source_head_pin",H.sha256(peel)==="856b24219f783008ab90337f0f2ec24a5c6a20ca04932cbd62b80336a3cfe4d4");
 c("private_source_head_contract",ph.includes("(K F : List Nat) (n : Nat) (hK : bounded K) (hn : n=6 ∨ n=15)")&&ph.includes("phase6Residual K n=F++[4]")&&ph.includes("∃ k L, bounded L ∧ K=k::L ∧ (k=8 ∨ k=17)"));
 c("private_module_identifier_exact",s.includes("`P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFourteenPeel")&&s.includes("`UniformCapLeftTailDynamics.OpeningThirteenTwelveFourteenPeel.phase6_fourteen_source_head"));
 c("private_head_call_arity",s.includes("ffba_fourteen_next_source_head K F n hK hn hfull h14"));
 c("accepted_residual_macro_definition",i.nextBounds.includes('macro "ffba_next_head_residual_cons" : term =>')&&i.nextBounds.includes("`UniformCapLeftTailDynamics.PhaseFourSevenSixteenFront.phase6_residual_cons"));
 const ci=H.inspectLeanSource(i.residualCons),ch=ci.declarations["UniformCapLeftTailDynamics.PhaseFourSevenSixteenFront.phase6_residual_cons"].header;
 c("accepted_residual_contract",ch.includes("(G : List Nat) (m a : Nat)")&&ch.includes("(hk : (m+a/10)/10=m/10)")&&ch.includes("phase6Residual G m"));
 c("residual_call_arity_and_true_quotient",s.includes("have hlow : (k+n/10)/10=k/10")&&s.includes("ffba_next_head_residual_cons L k n hlow"));
 c("whole_terminal_retained",s.includes("phase6Residual L k=F.tail++[4]")&&s.includes("have he := congrArg List.tail hfull"));
 c("lower_nil_boundary",s.includes("cases F with\n    | nil => simp at h14")&&s.includes("[hnil,List.nil_append,List.headD_cons] at hbound"));
 c("bounded_reverse_actual_carry",s.includes("exit_bound (b::P).reverse 0 (by decide)")&&s.includes("hL x (List.mem_reverse.mp hx)"));
 c("same_complete_G",s.includes("let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0++[8]")&&s.includes("have hEword : E=9::G"));
 c("raw_late_no_unneeded_bound",!si.declarations["UniformCapLeftTailDynamics.ThirteenTwelveFourteenNextHead.fourteen_next_head"].header.includes("bounded"));
 c("actual_tail_scalar",s.includes("(f+exitCarry T.reverse 0)/10=0")&&s.includes("(f+1)%10+(f+exitCarry T.reverse 0)%10≤9"));
 c("following_true_carry_zero",s.includes("have hnext : exitCarry T.reverse 0=0 := by omega"));
 c("linked_F14_row",i.linked.includes("(f=14 ∧ c=0 ∧ e=9 ∧ k=0 ∧ d=15)"));
 c("no_proof_holes",!/\b(?:sorry|admit|native_decide)\b/.test(s)&&!/^axiom\s/m.test(s));
 c("accounting_namespace_open",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
 c("outside37_preserved",JSON.parse(i.currentPacket["correction.json"]).outside_frozen_completion37===true&&JSON.parse(i.originalPacket["manifest.json"]).outside_frozen_completion37===true);
 return checks;
}

function f14ReviewStage3(i,H){
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass});
 const expected={front:"d352b2a7a42a32abea19844d21ac47864e2110c092de0ce52fe218b788d56699",peel:"78d3b543f39ff4676d3711aee88f7a9add43f05b3c28f2dadf3b1b3204d69782",late:"d1b8432a4155e206f5a01a03aaa67b3a9c1676b360b1c31e0580efa6ad8a0c01",linked:"97b313503b1b7427dc89463af2ce2ce80dcb22a151c8f330cc42de1de4a56ebc"};
 for(const [name,sha]of Object.entries(expected))c("adopted_full_review_"+name,H.sha256(i.reviews[name])===sha);
 for(const row of i.acceptedTuples){const s=i.acceptedSourceTexts[row.module];c("accepted_tuple_source_"+row.module,typeof s==="string"&&H.sha256(s)===row.source_sha256);c("accepted_tuple_core_"+row.module,JSON.stringify(i.core.pairs.find(r=>r.module===row.module))===JSON.stringify(row));}
 return checks;
}

function validateF14NextReview(i,H) {
 const checks=[...f14ReviewStage1(i,H),...f14ReviewStage2(i,H),...f14ReviewStage3(i,H)];
 return {checks,passed:checks.filter(r=>r.pass).length,total:checks.length,pass:checks.every(r=>r.pass)};
}
