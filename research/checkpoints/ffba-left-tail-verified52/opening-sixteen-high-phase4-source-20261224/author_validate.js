function validate(input,p,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of input.files)ck("exact-file:"+r.path,typeof p[r.path]==="string"&&H.sha256(p[r.path])===r.sha256&&H.utf8(p[r.path]).length===r.utf8_bytes);
 const s=p[input.source_path],ins=H.inspectLeanSource(s),headers=x=>Object.fromEntries(Object.entries(x.declarations).map(([k,v])=>[k,v.header]));
 ck("source-exact",H.sha256(s)===input.source_sha256&&H.utf8(s).length===input.source_utf8_bytes);
 ck("source-blob-readback",input.source_blob_readback_exact);
 ck("one-direct-import",ins.imports.length===1&&same(ins.imports,input.expected_imports));
 ck("two-endpoint-audits",ins.audits.length===2&&same(ins.audits,input.expected_audits));
 ck("five-complete-headers",Object.keys(ins.declarations).length===5&&same(headers(ins),input.expected_headers));
 const parent=p["support/RootEightThirteenTwelveSixteenHighOpening.lean"],pi=H.inspectLeanSource(parent);
 const oldName="returning_phase10_twelve_one_sixteen_high_opening",newName="returning_phase10_twelve_one_sixteen_high_phase4";
 const ph=pi.declarations["UniformCapLeftTailDynamics."+oldName].header,ch=ins.declarations["UniformCapLeftTailDynamics."+newName].header;
 ck("complete-parent-header-prefix",ch.startsWith(ph.replace("theorem "+oldName,"theorem "+newName).replace(/ :=$/,"")+" ∧\n"));
 const final=t=>{const a=t.slice(t.lastIndexOf("\n  exact ⟨"));return a.slice("\n  exact ⟨".length,a.indexOf("⟩\n\n#print")).split(",").map(x=>x.trim()).filter(Boolean);};
 const pc=final(parent),nc=final(s);
 ck("parent158-identity",pc.length===158&&same(pc,input.parent_constructor));
 ck("new159-prefix158",nc.length===159&&same(nc.slice(0,158),pc)&&nc[158]==="hhigh_peel");
 const body=s.slice(s.indexOf(":= by",s.indexOf("theorem "+newName)));
 ck("one-original-parent-producer",(body.match(new RegExp(oldName+"\\n","g"))||[]).length===1);
 for(const [name,token]of Object.entries({
 same_LjN:":= hsixteen_next h16",same_high_state:":= hhigh h16",
 same_SevenThirteenPeel:"hseven hstate.1",same_original_J:"using hJword",
 same_original_phase4:"simpa only [hJ9] using h4C2",
 exact_raw_call:"C2 D2 E2 N k hC2 hD2 hE2 hk hD2f hD2r h4N hC2map h2E2",
 same_N_rows:"using hrows",actual_N_low1:"using hLimage",actual_N_forward1:"using hNf",
 full_phase6_tail:"PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4]",
 phase4_terminal10:"phase4Residual C3 10=N++[10]",
 phase2_terminal16:"phase2Residual E3 e=D3++[16]",
 phase3_whole_alignment:"C3=N152CarrySeparation.NeutralRunInverse.aligned D3 0 1",
 D3_forward:"exitCarry D3 0=1",D3_reverse:"exitCarry D3.reverse 1=0",
 C2_forward:"exitCarry C2 1=exitCarry C3 1",C2_reverse:"exitCarry C2.reverse 1=1",
 true_phase2_quotient:"(e+k/10)/10=e/10",
 E2_forward:"exitCarry E2 (k/10)=exitCarry E3 (e/10)",
 E2_reverse:"exitCarry E2.reverse 0=(e+exitCarry E3.reverse 0)/10",
 positive_source_bound:"1≤(phase2Residual E k).headD 0",
 zero_preimage:"D2 C3 0 0 1 0 1 hD2",five_preimage:"D2 C3 0 0 10 5 0 hD2",
 zero_excluded:"have hbad : 1≤(0 : Nat)",C3_nonempty:"have hC3ne : C3≠[]",
 D3_nonempty:"have hD3ne : D3≠[]",E3_nonempty:"have hE3ne : E3≠[]",
 second_source_pairs:"have he : e=3 ∨ e=12",getLast_exact:"List.getLastD_concat"
 }))ck(name,s.includes(token));
 const deps=JSON.parse(p["dependency_bindings.json"]),contracts=JSON.parse(p["complete_api_contracts.json"]);
 for(const r of deps.support_files)ck("support-pin:"+r.path,H.sha256(p[r.path])===r.sha256&&H.utf8(p[r.path]).length===r.utf8_bytes);
 for(const r of deps.adopted_review_files)ck("review-pin:"+r.path,H.sha256(p[r.path])===r.sha256&&H.utf8(p[r.path]).length===r.utf8_bytes);
 const peel=H.inspectLeanSource(p["support/RootEightOpeningThirteenTwelvePhaseFourPeel.lean"]),opening=H.inspectLeanSource(p["support/RootEightOpeningThirteenTwelveFront_current77fc.lean"]);
 ck("phase4-private-header",peel.declarations["UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase4_cons_stable"].header===contracts.private_headers.phase4_cons_stable);
 ck("phase2-private-header",peel.declarations["UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase2_cons_stable"].header===contracts.private_headers.phase2_cons_stable);
 ck("aligned-private-header",opening.declarations["UniformCapLeftTailDynamics.OpeningThirteenTwelve.aligned_head_with_ports"].header===contracts.private_headers.aligned_head_with_ports);
 for(const r of deps.accepted_support_tuples){const n=r.module.split(".").pop()+".lean";ck("accepted-tuple:"+r.module,H.sha256(p["support/"+n])===r.source_sha256);}
 const span=t=>{const b=t.indexOf("private theorem aligned_head_with_ports");return t.slice(b,t.indexOf("/-- The six rows",b));};
 ck("current-private-body-exact-history",span(p["support/RootEightOpeningThirteenTwelveFront_current77fc.lean"])===span(p["support/history/RootEightOpeningThirteenTwelveFront_85f368.lean"]));
 ck("no-new-axiom-or-bypass",!/\b(sorry|admit|axiom|native_decide|run_tac)\b/.test(s.replace(/#print axioms[^\n]*/g,"")));
 ck("no-unavailable-reduceEq",!s.includes("Nat.reduceEq"));
 ck("no-procedure-in-rewrite",!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/.test(s));
 ck("no-forall-finite-census",!s.includes("Fin 19")&&!s.includes("decide +kernel"));
 ck("fixed-options",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 ck("no-proof-execution",input.native_executions===0&&input.numeric_enumeration_executions===0&&input.accepted_proof_replays===0);
 return {schema:"p196-author-source-text-api-validation/v1",status:checks.every(x=>x.pass)?"PASS_TEXT_HASH_API_TRANSPORT_ONLY":"FAIL",source_sha256:input.source_sha256,check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),native_acceptance:"PENDING",independent_review:"PENDING"};
}
