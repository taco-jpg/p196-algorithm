function reviewThreeSixNine(i,U,G,P){
 const checks=[],check=(id,ok,detail=null)=>checks.push({id,pass:!!ok,detail}),enc=s=>U.utf8encode(s),pin=s=>{const b=enc(s);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha:G(b,U)}};
 const verify=(id,file,expected)=>{const p=pin(file.content);check(id+"_bytes",p.bytes===expected.bytes);check(id+"_sha256",p.sha256===expected.sha256);check(id+"_git",p.git_blob_sha===(expected.git_blob||expected.git_blob_sha)&&file.sha===p.git_blob_sha);return p;};
 const r=i.inherited_reuse,p=r.direct_public_provider,files=i.files;
 verify("candidate_source",files.source,i.pins.source);verify("candidate_audit",files.audit,i.pins.audit);
 verify("accepted_generic_source",files.generic_source,r.accepted_generic_source.pin);
 verify("accepted_small_ng_source",files.small_source,r.accepted_small_ng_source.pin);
 verify("accepted_generic_result",files.generic_result,r.accepted_generic_source.receipt_pin);
 verify("accepted_small_result",files.small_result,r.accepted_small_ng_source.receipt_pin);
 verify("accepted_affine_source",files.affine_source,i.affine_pin);
 verify("global_source",files.global_source,p.source_pin);
 verify("global_acceptance",files.global_acceptance,p.acceptance_pin);
 verify("global_saved_intake",files.global_intake,p.intake_pin);
 const source=files.source.content,audit=files.audit.content,decl=P.declarations(source),main=P.declarations(files.generic_source.content),small=P.declarations(files.small_source.content),affine=P.declarations(files.affine_source.content);
 check("initial_actual_pair",i.initial_pair.sha==="6ca4c79b86bb629a49955247360fa7076e95a095"&&i.initial_pair.parents.length===1&&i.initial_pair.parents[0].sha==="327cdb7ca64714f1d178cb2449f91ab475c5b4ad"&&i.initial_delta.changes.length===2&&i.initial_delta.changes.every(c=>!c.old));
 check("corrected_actual_pair",i.pair.sha==="ef61f882219085060851700df2630e7a42c0a2d3"&&i.pair.parents.length===1&&i.pair.parents[0].sha===i.initial_pair.sha&&i.correction_delta.changes.length===1);
 check("one_separator_correction_only",i.initial_source.replace(i.correction.old,i.correction.new)===source&&enc(i.initial_source).length===enc(source).length+1);
 check("sixteen_declarations",decl.length===16);
 for(const name of i.reused_names){const mine=decl.find(d=>d.name===name),donor=(name==="ng_zero_one_up_to_eight"?small:name==="affine_low_carry"?affine:main).find(d=>d.name===name);check("literal_accepted_"+name,mine?.whole===donor?.whole&&mine?.private);}
 check("twelve_private_reuses",i.reused_names.length===12);
 const generic=JSON.parse(files.generic_result.content),smallResult=JSON.parse(files.small_result.content);
 check("generic_saved_full_native",generic.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&generic.checks_failed===0&&generic.checks_passed===531);
 check("small_saved_full_native",smallResult.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&smallResult.checks_failed===0&&smallResult.checks_passed===429);
 for(const[module,f,result]of [
 ["P196.Actual196NongrowthAdjacency.SixteenNineNineFivePredecessorProfile",files.generic_source,generic],
 ["P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile",files.affine_source,generic],
 ["P196.Actual196NongrowthAdjacency.TwoElevenThirteenAffineIncomingProfile",files.small_source,smallResult]]){
   const a=result.accepted.find(x=>x.module===module),b=pin(f.content);
   check("accepted_source_binding_"+module,!!a&&a.source_bytes===b.bytes&&a.source_sha256===b.sha256);
   check("accepted_three_stages_"+module,!!a&&a.stage_receipts.length===3&&a.stage_receipts.every(s=>s.status==="PASS"));
 }
 const global=JSON.parse(files.global_acceptance.content),intake=JSON.parse(files.global_intake.content),gdecl=P.declarations(files.global_source.content).find(d=>d.name==="actual196_outer_one_tail");
 check("global_public_type_literal",gdecl.raw_type===p.raw_type);
 check("global_five_callers",JSON.stringify(P.explicitArguments(gdecl.raw_type))===JSON.stringify(["t","d","W","hc","hzero"]));
 check("global_no_clock_or_width_guard",!p.extra_positive_clock_guard&&!p.extra_width_guard);
 check("global_exact_actual_application",source.includes("        (k-1) r L hprev hp0n")&&source.includes("have hbound := hglobal.1"));
 check("global_accepted_source",global.status==="STANDALONE_ACCEPTED_MODULE"&&global.module===p.module&&global.source_bytes===p.source_pin.bytes&&global.source_sha256===p.source_pin.sha256);
 check("global_three_original_stages",global.stage_receipts.length===3&&global.stage_receipts.every(x=>x.status==="PASS"));
 check("global_saved_intake_518",intake.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&intake.checks_passed===518&&intake.checks_failed===0);
 check("global_existing_original_object",global.object.bytes===i.expected_old_global.bytes&&global.object.sha256===i.expected_old_global.sha256);
 check("only_existing_foundation_global_imports",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 check("no_source_admissions",!/\b(sorry|admit|axiom|native_decide)\b/.test(source));
 const publicDecl=decl.filter(d=>!d.private),audits=P.auditExamples(audit),name="actual196_three_six_nine_incoming_profile",module="P196.Actual196NongrowthAdjacency.ThreeSixNineIncomingProfile",endpoint=module+"."+name;
 check("single_public_endpoint",publicDecl.length===1&&publicDecl[0].name===name);
 const t=publicDecl[0].raw_type;
 check("one_exact_full_audit_type",audits.length===1&&audits[0].raw_type===t);
 check("complete_raw_and_trim_sizes",enc(t).length===998&&enc(t.trim()).length===992);
 check("exact_nine_callers",JSON.stringify(P.explicitArguments(t))===JSON.stringify(["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 check("original_actual_current_hypotheses",t.includes("(hk : 0 < k)")&&t.includes("(hcanon : Canonical (orbit 196 k) d W)")&&t.includes("(hW : 4 ≤ W)")&&t.includes("columnSum d W 0 = 3")&&t.includes("columnSum d W 1 = 6")&&t.includes("columnSum d W 2 = 9"));
 check("same_actual_predecessor_retained",t.includes("Canonical (orbit 196 (k-1)) r L")&&t.includes("Admissible L (columnSum r L)")&&t.includes("nextWidth (columnSum r L) L = W")&&t.includes("∀ i : Nat, i < W →"));
 check("growth_and_width_guard_retained",t.includes("6 ≤ W")&&t.includes("5 ≤ L")&&t.includes("carry (columnSum r L) L = 1 ∧ L+1 = W"));
 check("all_affine_choices_retained",t.includes("∃ u v t : Nat, u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1")&&t.includes("[12,3+9*u,6+9*v]"));
 check("complete_corrected_cut_lists",t.includes("= [0,1,u,v]")&&t.includes("= [1,u,v,t]"));
 check("correct_width_five_and_six_guards",t.includes("(L = 5 → v = 0 ∧ t = u)")&&t.includes("(L = 6 → t = v)"));
 check("actual_cut_witness_definitions",source.includes("let u := carry p (L-1)")&&source.includes("let v := carry p (L-2)")&&source.includes("let t := carry p (L-3)"));
 check("current_width_four_reflection",source.includes("rw [hi,h1,h2] at hs"));
 check("predecessor_width_four_reflection",source.includes("rw [hi,hp1,hp2] at hs"));
 check("width_five_center_parity",source.includes("have hcenter : columnSum r L 2 = r 2 + r 2")&&source.includes("have hv0 : v = 0 := by omega"));
 check("typed_five_six_cut_equalities",source.includes("exact ⟨hv0,hcut.symm.trans hl2⟩")&&source.includes("exact hcut.symm.trans hl3"));
 check("nongrowth_actual_global_contradiction",source.includes("have hp0n : columnSum r L 0 = 1")&&source.includes("have hp1n : columnSum r L 1 = 13")&&source.includes("Actual196OuterOneGlobal.actual196_outer_one_tail"));
 check("two_new_symbolic_scalar_lemmas",i.new_scalar_names.length===2&&i.new_scalar_names.every(n=>decl.some(d=>d.name===n&&d.private)));
 check("new_scalars_case_all_relevant_bits",decl.find(d=>d.name===i.new_scalar_names[0]).body.includes("rcases hvCases")&&decl.find(d=>d.name===i.new_scalar_names[1]).body.includes("rcases htCases"));
 check("standalone_audit_scope",audit.includes("open DecimalDigits FoldedDecimal Lychrel196")&&audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false")&&audit.startsWith("import "+module+"\n"));
 check("audit_exact_endpoint_application",audit.includes(endpoint+"\n    k W d hk hcanon hW h0 h1 h2"));
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-r95-three-six-nine-author-checks-v1",status:failed.length?"BLOCKED":"SOURCE_API_STATIC_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed,module,endpoints:[endpoint],source:pin(source),audit:pin(audit),full_type_count:1,raw_public_types:{[endpoint]:t},raw_expanded_types:{[endpoint]:audits[0].raw_type},full_public_types:{[endpoint]:t.trim()},full_expanded_types:{[endpoint]:audits[0].raw_type.trim()},argument_order:{[endpoint]:P.explicitArguments(t)},explicit_argument_counts:{[endpoint]:9},raw_type_bytes:998,trimmed_type_bytes:992,reused_private_declarations:12,new_symbolic_scalar_lemmas:2,new_scalar_diagnostic_runs:0,accepted_proof_executions:0,native_runs:0,native_acceptance:false,original_endpoint_requests:0,object_byte_reads:0,original196_status:"UNDECIDED"};
}
