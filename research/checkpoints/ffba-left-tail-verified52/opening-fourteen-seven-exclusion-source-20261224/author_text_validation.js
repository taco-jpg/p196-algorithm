function validate(input,H) {
 const checks=[],f=input.files,s=f[input.source_name],ins=H.inspectLeanSource(s);
 const check=(name,ok)=>checks.push({name,pass:Boolean(ok)});
 for(const r of input.file_bindings){check("sha:"+r.path,H.sha256(f[r.path])===r.sha256);check("bytes:"+r.path,H.utf8(f[r.path]).length===r.utf8_bytes);}
 const b=JSON.parse(f["dependency_bindings.json"]),core=JSON.parse(f["accepted501_core.json"]);
 check("exact501",core.pairs.length===501&&H.sha256(f["accepted501_core.json"])===b.author_context.core_sha256);
 check("imports",JSON.stringify(ins.imports)===JSON.stringify(b.direct_pending.map(r=>r.module)));
 for(const r of b.direct_pending){check("direct:"+r.module,H.sha256(f[r.source_path])===r.source_sha256);check("review:"+r.module,H.sha256(f[r.independent_review_path])===r.independent_review_sha256&&r.native_gate==="PENDING");}
 for(const r of b.accepted_api_tuples)check("accepted:"+r.module,JSON.stringify(core.pairs.find(x=>x.module===r.module))===JSON.stringify(r));
 const own=JSON.parse(f["all_headers.json"]),reg=JSON.parse(f["axiom_registry.json"]),api=JSON.parse(f["complete_api_contracts.json"]);
 check("eight_complete_headers",Object.keys(ins.declarations).length===8&&JSON.stringify(own.declarations)===JSON.stringify(ins.declarations));
 check("two_exact_audits",ins.audits.length===2&&JSON.stringify(ins.audits)===JSON.stringify(reg.endpoints)&&reg.module===input.module);
 for(const r of api.contracts){const d=H.inspectLeanSource(f[r.source_path]).declarations[r.name];check("api:"+r.name,d&&d.header===r.header&&H.sha256(f[r.source_path])===r.source_sha256);}
 const early=f["support/RootEightOpeningThirteenTwelveFourteenPeel.lean"];
 check("exact_early_abbrev",early.includes(api.early_tail_abbrev));
 check("private_macro_origin",early.includes(api.adopted_macro.private_module)&&early.includes(api.adopted_macro.private_name));
 const parent=f["support/RootEightThirteenTwelveFourteenLateReverse.lean"];
 const p=parent.lastIndexOf("  exact ⟨hold,"),q=parent.indexOf("⟩",p);
 const a=parent.slice(p+9,q).split(",").map(x=>x.trim()).filter(Boolean);
 const c=s.indexOf("  obtain ⟨hold,"),d=s.indexOf("⟩ :=",c);
 const z=s.slice(c+10,d).split(",").map(x=>x.trim()).filter(Boolean);
 const saved=JSON.parse(f["physical_constructor_binding.json"]);
 check("exact71_physical_fields",a.length===71&&JSON.stringify(a)===JSON.stringify(z)&&JSON.stringify(a)===JSON.stringify(saved.producer_fields));
 const required=[
 ["sameF_tail3","fun W : List Nat => W.tail.tail.tail"],
 ["sameQ_word","h7word.symm.trans hrow7"],
 ["distinct_early_words","(C0 D0 E0 J0 K0 : List Nat)"],
 ["complete_early_relation","(hpeel : FourteenPhaseFourTail C D E J K F k)"],
 ["complete_late_word","(hWmap : W=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])"],
 ["actual_F_tail_port","(hFr : exitCarry F.tail.reverse 0=0)"],
 ["actual_W_tail_port","(hWr : exitCarry W.tail.reverse 0=0)"],
 ["actual_aligned_low","aligned D4 (d/10) 1"],
 ["phase4_neutral_low1_terminal10","phase4Tail C4 9 1=J2++[10]"],
 ["phase6_terminal4","phase6Residual L 17=H++[4]"],
 ["D4_nonempty_port","have hD4f : exitCarry D4 0=1"],
 ["J2_nonempty_port","have hJ2f : exitCarry J2 0=1"],
 ["J2_lower","have hJ2low : 9≤J2.headD 0"],
 ["J2_upper","have hJ2upper : J2.headD 0≤8"],
 ["macro_exact_arguments","ffba_fourteen_phase4_tail_cons C4 9 9 1"],
 ["heartbeats_unchanged","set_option maxHeartbeats 4000000"],
 ["recursion_unchanged","set_option maxRecDepth 10000"],
 ["explicit_names","set_option autoImplicit false"],
 ["sync_elaboration","set_option Elab.async false"]
 ];
 for(const[n,t]of required)check(n,s.includes(t));
 check("phase2_terminal16",api.early_tail_abbrev.includes("phase2Residual E3 e=D3++[16]"));
 check("no_holes",!/^\s*(?:axiom|opaque)\s/m.test(s)&&!/\b(?:sorry|admit|native_decide|run_tac|evalTactic|by_contra)\b/.test(s));
 check("no_finite_census",!/\bFin\s+\d+|\binterval_cases\b/.test(s));
 check("no_simp_procedure_rw",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/s.test(s));
 check("no_closed_sequential_decide",!/\brw\s*\[[^\]]*\]\s*;\s*decide/s.test(s));
 check("outside36_pending",b.scope==="OUTSIDE_FIXED_COMPLETION36"&&reg.status==="ALL_OWN_AND_PENDING_DEPENDENCY_GATES_PENDING");
 return {schema:"p196-source-data-only-author-validation/v1",status:checks.every(x=>x.pass)?"PASS_TEXT_HASH_INTERFACE_ONLY":"FAIL",check_count:checks.length,checks,compiler_executed:false,proof_gate_executed:false,numeric_enumeration_executed:false,accepted_replay_executed:false};
}
