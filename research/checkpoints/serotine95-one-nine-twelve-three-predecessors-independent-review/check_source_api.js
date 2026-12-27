function reviewJointSources(I,H,L) {
  const checks=[], check=(scope,id,pass,detail=null)=>checks.push({scope:Array.isArray(scope)?scope:[scope],id,pass:!!pass,detail});
  const both=["consumer","provider"], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const C=I.current_files,E=I.external_files,T=I.historical_files;
  const json=k=>JSON.parse(C[k].content),cSource=C[I.configuration.consumer.source_key].content,cAudit=C[I.configuration.consumer.audit_key].content,pSource=C[I.configuration.provider.source_key].content,pAudit=C[I.configuration.provider.audit_key].content;
  function validateRecord(label,r,scope){
    check(scope,"whole_text/"+label,r.complete===true&&pin(H(r.content),r));
    const chain=r.binding.chain,meta=I.commit_records[r.commit];
    check(scope,"actual_path/"+label,!!meta&&meta.sha===r.commit&&chain.length===r.path.split("/").length&&chain[0].tree===meta.tree.sha&&chain.every((x,i)=>x.path===r.path.split("/")[i]&&(i===0||x.tree===chain[i-1].sha))&&chain.at(-1).sha===r.git_blob&&chain.at(-1).size===r.bytes&&r.binding.entry.sha===r.git_blob);
  }
  for(const [k,r]of Object.entries(C))validateRecord("current/"+k,r,k.split("/")[0]);
  for(const [k,r]of Object.entries(E))validateRecord("external/"+k,r,k.startsWith("provider_origin")||["foundation","foundation_acceptance","project_closure","original_graft_bindings"].includes(k)?both:"consumer");
  for(const [k,r]of Object.entries(T))validateRecord("historical/"+k,r,k.startsWith("consumer")?"consumer":both);
  check(both,"all_current_author_files_bound",Object.keys(C).length===38&&Object.values(C).every(r=>r.commit===I.author_final));
  check(both,"author_final_actual_parent",eq(I.actual_metadata.binding.parents.map(x=>x.sha),[I.configuration.provider.origin]));
  check(both,"provider_receiving_actual_parent",eq(I.actual_metadata.provider.parents.map(x=>x.sha),[I.configuration.consumer.origin]));
  check("consumer","consumer_correction_actual_parent",eq(I.actual_metadata.consumer.parents.map(x=>x.sha),[I.actual_metadata.blocked.sha]));
  const types={consumer:L.inspectTypes(cSource,cAudit),provider:L.inspectTypes(pSource,pAudit)};
  for(const role of ["consumer","provider"]){
    const cfg=I.configuration[role],S=C[cfg.source_key],A=C[cfg.audit_key],Q=types[role],d=Q.publics[0],a=Q.examples[0],fq=cfg.module+"."+cfg.endpoint;
    check(role,"source_expected_identity",pin(S,cfg.source_pin)&&pin(S,E[role+"_origin_source"])&&E[role+"_origin_source"].commit===cfg.origin);
    check(role,"audit_expected_identity",pin(A,cfg.audit_pin)&&pin(A,E[role+"_origin_audit"])&&E[role+"_origin_audit"].commit===cfg.origin);
    check(role,"exact_public_endpoint",Q.publics.length===1&&d.name===cfg.endpoint&&d.kind==="theorem");
    check(role,"explicit_caller_order",eq(Q.binders[0].arguments,cfg.callers));
    check(role,"one_complete_literal_imported_type",Q.examples.length===1&&d.raw_type===a.raw_type);
    check(role,"exact_raw_and_trimmed_intervals",H(d.raw_type).bytes===cfg.raw_bytes&&H(d.raw_type.trim()).bytes===cfg.trim_bytes);
    check(role,"full_audit_application",L.normalize(a.body.replace(/^\s*by\s+exact\s+/,""))===L.normalize(fq+" "+cfg.callers.join(" ")));
    check(role,"source_namespace_exact",S.content.includes("namespace "+cfg.module+"\n")&&S.content.trimEnd().endsWith("end "+cfg.module));
    check(role,"audit_import_exact",eq([...L.masked(A.content).matchAll(/^import (.+)$/gm)].map(x=>x[1]),[cfg.module]));
    for(const [kind,body]of [["source",S.content],["audit",A.content]]){
      const clean=L.masked(body);
      check(role,kind+"_one_endpoint_axiom_command",eq([...clean.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[fq]));
      check(role,kind+"_autoImplicit_false",clean.includes("set_option autoImplicit false")&&!clean.includes("set_option autoImplicit true"));
      check(role,kind+"_no_unfinished_or_replacement_axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(clean.replace(/^#print axioms .*$/gm,"")));
      check(role,kind+"_no_evaluation_command",!/^#(?:eval|reduce|synth|check)\b/m.test(clean));
    }
  }
  check("consumer","exact_five_direct_imports",eq([...cSource.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile","P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile","P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile","P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction"]));
  check("provider","foundation_only_direct_import",eq([...pSource.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
  check("consumer","standalone_audit_namespace_and_strict_async",cAudit.includes("open DecimalDigits FoldedDecimal Lychrel196")&&cAudit.includes("set_option Elab.async false")&&cSource.includes("set_option Elab.async false"));
  check("provider","standalone_audit_namespace_scope",pAudit.includes("open DecimalDigits Lychrel196")&&pSource.includes("open DecimalDigits Lychrel196"));
  check("provider","source_explicit_async_and_audit_qualification",pSource.includes("set_option Elab.async false")&&!pAudit.includes("set_option Elab.async"),"Audit omits an explicit Elab.async option; a future strict native invocation must supply -DElab.async=false. No native parsing is claimed.");
  const CI=json("consumer/INPUTS.json"),PItext=JSON.parse(C["provider/SOURCE_INPUTS_INDEX.json"].content);
  const partTexts=PItext.parts.map((r,i)=>{const x=C["provider/"+r.path];check("provider","author_input_part_"+i,pin(H(x.content),r));return x.content;});
  const PIt=partTexts.join(""),PI=JSON.parse(PIt);
  check("provider","complete_author_input_concat",pin(H(PIt),PItext.whole));
  check("consumer","author_input_current_source_and_audit",CI.source===cSource&&CI.audit===cAudit);
  check("provider","author_input_current_source_and_audit",PI.source===pSource&&PI.audit===pAudit);
  check(both,"same_accepted_foundation_text",PI.foundation.body===E.foundation.content&&CI.dependencies.foundation.content===E.foundation.content);
  check("provider","saved_acceptance_text_is_exact",PI.accepted_restoration.body===E.foundation_acceptance.content);
  check("provider","retained_project_closure_is_exact",PI.project_closure.body===E.project_closure.content&&PI.original_git_bindings.body===E.original_graft_bindings.content);
  const oldParser=new Function(C["consumer/declarations.js"].content+";return {declarations,auditExamples,explicitArguments};")();
  const cAuthor=new Function(C["consumer/verify_source.js"].content+";return verifyHistorySource;")()(CI,oldParser);
  const pAuthor=new Function(C["provider/check_source.js"].content+";return checkWidthFiveSource;")()(PI,H,oldParser);
  check("consumer","returned_author_22_exact",eq(cAuthor,json("consumer/AUTHOR_CHECKS.json"))&&cAuthor.checks_passed===22&&cAuthor.checks_failed===0);
  check("provider","returned_author_73_exact",eq(pAuthor,json("provider/AUTHOR_CHECKS.json"))&&pAuthor.checks_passed===73&&pAuthor.checks_failed===0);
  const old19=JSON.parse(T["consumer904/AUTHOR_CHECKS.json"].content);
  check("consumer","historical_19_checks_retained",old19.checks_passed===19&&eq(cAuthor.checks.slice(0,19),old19.checks));
  check("consumer","only_three_provider_checks_added",cAuthor.checks.length===old19.checks.length+3);

  const previous=L.inspectTypes(E.blocked_source.content,E.blocked_audit.content);
  check("consumer","blocked_source_is_complete_input",CI.type_revision.before_source===E.blocked_source.content&&pin(H(CI.type_revision.before_source),CI.type_revision.before_source_pin));
  check("consumer","blocked_audit_is_complete_input",CI.type_revision.before_audit===E.blocked_audit.content&&pin(H(CI.type_revision.before_audit),CI.type_revision.before_audit_pin));
  for(const [kind,before,after]of [["source",E.blocked_source.content,cSource],["audit",E.blocked_audit.content,cAudit]]){
    check("consumer","exact_two_selected_row_corrections_"+kind,before.split("columnSum d L i").length===3&&after===before.split("columnSum d L i").join("columnSum r L i"));
    check("consumer","whole_inverse_"+kind,after.split("columnSum r L i").join("columnSum d L i")===before);
  }
  check("consumer","private_helper_whole_unchanged",types.consumer.declarations[0].whole===previous.declarations[0].whole);
  check("consumer","all_complete_proof_bodies_unchanged",types.consumer.declarations.length===previous.declarations.length&&types.consumer.declarations.every((x,i)=>x.body===previous.declarations[i].body));
  const D={};for(const key of ["off_diagonal","ten_seventeen_four","ten_eight_thirteen"]){
    const Q=L.inspectTypes(E[key+"_source"].content,E[key+"_audit"].content),R=JSON.parse(E[key+"_review"].content),d=Q.publics[0];
    D[key]=Q;
    check("consumer",key+"_genuine_source_identity",R.source.commit===E[key+"_source"].commit&&R.source.path===E[key+"_source"].path&&pin(R.source,E[key+"_source"]));
    check("consumer",key+"_genuine_audit_identity",R.audit.commit===E[key+"_audit"].commit&&R.audit.path===E[key+"_audit"].path&&pin(R.audit,E[key+"_audit"]));
    check("consumer",key+"_genuine_pass_native_pending",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.checks_failed===0&&R.native_acceptance===false&&R.blockers.length===0);
    check("consumer",key+"_literal_full_public_audit_type",Q.publics.length===1&&Q.examples.length===1&&d.raw_type===Q.examples[0].raw_type&&Object.values(R.full_public_types).includes(d.raw_type.trim()));
    check("consumer",key+"_seven_all_times_callers",eq(Q.binders[0].arguments,["k","W","d","hcanon","h0","h1","h2"]));
    check("consumer",key+"_input_body_exact",CI.dependencies[key].content===E[key+"_source"].content);
  }
  const A=L.timeNormalize(L.instantiate(D.ten_seventeen_four.binders[0].result,{k:"(k-1)",W:"L",d:"r",t:"s"}));
  const B=L.timeNormalize(L.instantiate(D.ten_eight_thirteen.binders[0].result,{k:"(k-1)",W:"L",d:"r",r:"p",L:"M",M:"N",v:"a",w:"b"}));
  const expected=D.off_diagonal.publics[0].raw_type.replace("6 ≤ W ∧","11 ≤ k ∧ 9 ≤ W ∧").trimEnd()+" ∧ ((u = 1 ∧ v = 0 ∧ "+A+") ∨ (u = 0 ∧ v = 1 ∧ "+B+"))";
  const raw=types.consumer.publics[0].raw_type,normal=L.normalize(raw);
  check("consumer","entire_public_type_reconstructed_from_three_actual_interfaces",L.normalize(expected)===normal);
  check("consumer","branch_A_author_document_equals_independent_instantiation",L.normalize(A)===L.normalize(CI.branch_A));
  check("consumer","branch_B_author_document_equals_independent_instantiation",L.normalize(B)===L.normalize(CI.branch_B));
  const transports=[];
  for(const [branch,original,instantiated]of [["outer",D.off_diagonal.binders[0].result,D.off_diagonal.binders[0].result],["A",D.ten_seventeen_four.binders[0].result,A],["B",D.ten_eight_thirteen.binders[0].result,B]]){
    const fields=L.fields(instantiated);
    for(let i=0;i<fields.length;i++){if(branch==="outer"&&i===0)continue;const found=normal.includes(L.normalize(fields[i]));check("consumer","complete_field_transport_"+branch+"_"+i,found);transports.push({branch,index:i,instantiated_field:fields[i],matched:found});}
  }
  check("consumer","no_extra_input_time_or_width_guard",types.consumer.binders[0].binders.length===6&&!/\b(?:hk|hW|hL)\s*:/.test(types.consumer.binders[0].parameter_text));
  check("consumer","two_inherited_joins_target_exact_selected_row",raw.split("columnSum r L i").length===3&&!raw.includes("columnSum d L i"));
  check("consumer","outer_join_targets_original_row",raw.includes("nextColumns (columnSum r L) L i = columnSum d W i"));
  check("consumer","both_calls_use_same_r_at_k_minus_one",cSource.includes("(k-1) L r hr hp0 hp18 hp213")&&cSource.includes("(k-1) L r hr hp0 hp117 hp24"));
  check("consumer","both_full_provider_results_preserved",cSource.split("have hselected := hprofile").length===3&&cSource.split("simpa only [htime1,htime2] using hprofile").length===3);
  check("consumer","exact_nat_time_subtractions",cSource.includes("have htime1 : (k-1)-1 = k-2 := by omega")&&cSource.includes("have htime2 : (k-1)-2 = k-3 := by omega"));
  check("consumer","opposite_bits_derived_without_new_case_census",cSource.includes("have huCases : u = 0 ∨ u = 1 := by omega")&&cSource.includes("have hv1 : v = 1 := by omega")&&cSource.includes("have hv0 : v = 0 := by omega"));
  const cChecks=[
   ["private_helper_exact_inputs",types.consumer.declarations.length===2&&types.consumer.declarations[0].name==="selected_ng_g_width_eight"&&types.consumer.declarations[0].raw_type.includes("(hW : 6 ≤ W)")&&types.consumer.declarations[0].raw_type.includes("(hph3 : carry (columnSum p W) (W-3) = 0) : 8 ≤ W")],
   ["width_six_same_carry_collision",cSource.includes("have hi : W-3 = 3 := by omega")&&cSource.includes("rw [hi,hpl3] at hph3")],
   ["width_seven_q_width_six",cSource.includes("change columnSum q 6 2 = 9+9*t at hq2")&&cSource.includes("change carry (columnSum q 6) 3 = t at hql3")],
   ["same_q_column_symmetry",cSource.includes("columnSum_symmetric q 6 3 (by decide)")],
   ["delay_exact_column_and_admissible_symmetry",cSource.includes("folded_delay_update (columnSum q 6) 6 2")&&cSource.includes("(by decide) haq.2.2.2.1")],
   ["emission_exact_column_and_growing_carry",cSource.includes("folded_emission_overflow (columnSum q 6) 6 3 (by decide) hgq")],
   ["shared_reflected_residue_rewrites",cSource.includes("rw [hdelay,hsym,hq2,hql3] at he")],
   ["symbolic_modulo_identity",cSource.includes("have hmod : (9+9*t+t)%10 = 9 := by omega")&&9+1===10&&9<10],
   ["full_same_q_to_p_join_used_at_column_three",cSource.includes("(hcolsQ 3 (by decide)).symm.trans he")],
   ["same_p_carry_four_contradiction",cSource.includes("change (columnSum p 7 3 + carry (columnSum p 7) 3)/10 = 1")&&cSource.includes("rw [hp3,hpl3]")&&cSource.includes("rw [hpc4] at hph3")],
   ["no_higher_clock_assumption_in_width_helper",!/\bk\b/.test(types.consumer.declarations[0].raw_type)],
   ["width5_provider_called_at_same_q_clock",cSource.includes("((k-1)-2) q hqcanon5 hq05 hq15 hq25")],
   ["width5_branch_cut_derives_a_zero",cSource.includes("have ha0 : a = 0 := (hNfive hN).1")],
   ["width5_actual_canonical_row_preserved",cSource.includes("Canonical (orbit 196 ((k-1)-2)) q 5")&&cSource.includes("simpa only [hN] using hq")],
   ["width5_prefix_18_18_4_preserved",cSource.includes("simpa only [hN] using hq0")&&cSource.includes("simpa only [hN] using hq1")&&cSource.includes("simpa only [hN,ha0,Nat.mul_zero,Nat.add_zero] using hq2")],
   ["width_N_at_least_six_is_derived",cSource.includes("have hN6 : 6 ≤ N := by")&&cSource.includes("by_cases hN : N = 5")],
   ["branch_A_helper_receives_actual_carry_fields",cSource.includes("selected_ng_g_width_eight L p q s hL6 hs haq hgq hcolsQ hq2 hql3 hpl3 hph3")],
   ["original_clock_numeric_bound",cSource.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&cSource.includes("have hWV : W = V :=")],
   ["numeric_width_identified_with_same_current_canonical",cSource.includes("(orbit 196 k) d W hcanon).symm.trans")&&cSource.includes("(orbit 196 k) e V he)")],
   ["both_width_nine_and_clock_eleven_results",cSource.split("have hW9 : 9 ≤ W := by omega").length===3&&cSource.split("have hk11 : 11 ≤ k := by omega").length===3],
   ["all_times_conclusion_has_no_added_premise",raw.includes("11 ≤ k ∧ 9 ≤ W ∧")],
   ["small_decide_only_literal_index_bounds",(L.masked(cSource).match(/\bdecide\b/g)||[]).length===4&&cSource.split("(by decide)").length===5],
   ["new_scalar_or_orbit_enumeration_absent",!/#eval|native_decide|noPalindromeFor|finite_check_196|List\.range/.test(L.masked(cSource))]
  ];for(const [id,ok]of cChecks)check("consumer",id,ok);

  const FD=L.declarationList(E.foundation.content,["numeric196_width_bounds","decimalLength_of_canonical","palindrome_value_iff","no_palindrome_through_100","columnSum_symmetric","folded_delay_update","folded_emission_overflow","Canonical","Admissible"]),byName=n=>FD.find(d=>d.name===n);
  const publicDeps=[["numeric196_width_bounds","K+11 ≤ 4*W ∧ 2*W ≤ K+7"],["decimalLength_of_canonical","decimalLength n = L"],["palindrome_value_iff","Lychrel196.Palindrome (value d L)"],["no_palindrome_through_100","∀ k : Nat, k ≤ 100 → ¬ Palindrome (orbit 196 k)"]];
  for(const [name,part]of publicDeps){const d=byName(name),record=PI.public_dependencies.find(x=>x.name===name);check(both,"accepted_public_interface_"+name,!!d&&!d.private&&L.normalize(d.raw_type).includes(L.normalize(part))&&d.raw_type===record.raw_type&&record.proof_body_copied===false);}
  for(const name of ["columnSum_symmetric","folded_delay_update","folded_emission_overflow"]){const d=byName(name);check("consumer","foundation_public_interface_"+name,!!d&&!d.private);}
  check("consumer","admissible_symmetry_projection",L.normalize(byName("Admissible").body).includes(L.normalize("(∀ i, i < L → q i = q (L - 1 - i))")));
  check("provider","canonical_value_digits_lead_fields",L.normalize(byName("Canonical").body).includes(L.normalize("0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n")));
  const accepted=JSON.parse(E.foundation_acceptance.content),record=accepted.coverage.find(x=>x.module==="P196.Foundations.LychrelDigitSums"),closure=JSON.parse(E.project_closure.content).old_modules.find(x=>x.module===record.module);
  check(both,"accepted_foundation_record_identity",record.accepted_kernel_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"&&record.evidence==="A6 original ledger");
  check(both,"accepted_foundation_source_exact",record.files.some(x=>x.path==="lean/P196/Foundations/LychrelDigitSums.lean"&&x.bytes===E.foundation.bytes&&x.sha256===E.foundation.sha256));
  check(both,"accepted_object_identity_metadata_only",record.files.some(x=>x.path.endsWith("LychrelDigitSums.olean")&&x.bytes===13922984&&x.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"));
  check(both,"current_accepted_context_preserves_foundation",closure.source_bytes===E.foundation.bytes&&closure.source_sha256===E.foundation.sha256&&closure.canonical_replay_key===record.accepted_kernel_key&&closure.new_native_calls===0);
  const pChecks=[
   ["one_new_public_proof_no_private_copy",types.provider.declarations.length===1&&!types.provider.declarations[0].private],
   ["fixed_width_only_no_clock_premise",eq(types.provider.binders[0].arguments,["k","d","hc","h0","h1","h2"])&&types.provider.binders[0].parameter_text.includes("(hc : Canonical (orbit 196 k) d 5)")],
   ["false_conclusion_exact",types.provider.binders[0].result==="False"],
   ["accepted_width_bound_at_actual_k",pSource.includes("DecimalWidthGrowth.numeric196_width_bounds k")],
   ["canonical_width_uniqueness",pSource.includes("have hW : W = 5 :=")&&pSource.includes("(orbit 196 k) e W he).symm.trans")&&pSource.includes("(orbit 196 k) d 5 hc)")],
   ["derived_clock_at_most_nine",pSource.includes("have hk9 : k ≤ 9 := by omega")],
   ["accepted_finite_theorem_direct_application",pSource.includes("no_palindrome_through_100 k (Nat.le_trans hk9 (by omega))")],
   ["palindrome_value_uses_canonical_digit_and_lead",pSource.includes("palindrome_value_iff d 5 hc.2.1 (Or.inr hc.2.2.1)")],
   ["palindrome_same_actual_orbit_value",pSource.includes("simpa only [hc.2.2.2] using hpalValue")],
   ["only_five_digit_position_cases",pSource.includes("i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4")&&pSource.includes("rcases hi' with rfl | rfl | rfl | rfl | rfl")],
   ["no_new_decide_finite_or_orbit_evaluation",!/#eval|\bdecide\b|native_decide|noPalindromeFor|finite_check_196|List\.range/.test(L.masked(pSource))],
   ["shared_author_outline_labels",PI.ownership.delegating_owner==="Root95"&&PI.ownership.source_author==="R134"],
   ["no_new_census_in_author_record",PI.derivation.new_scalar_census===false&&PI.derivation.new_early_orbit_evaluation===false&&PI.derivation.new_finite_checker===false]
  ];for(const [id,ok]of pChecks)check("provider",id,ok);
  for(const [i,j,v]of [[0,4,18],[1,3,18],[2,2,4]])check("provider","exact_same_digit_equation_"+i,pSource.includes("change d "+i+" + d "+j+" = "+v+" at h"+i));
  for(const [i,v]of [[0,9],[1,9],[2,2],[3,9],[4,9]])check("provider","forced_digit_"+i,pSource.includes("have hd"+i+" : d "+i+" = "+v+" := by omega"));

  const bind=json("consumer/SOURCE_BINDING.json"),api=json("provider/API_BINDINGS.json"),pub=json("provider/SOURCE_PUBLICATION.json"),status=json("provider/SOURCE_STATUS.json"),seal=json("provider/PUBLICATION_READBACK.json");
  check(both,"current_actual_source_binding",bind.consumer_origin===I.configuration.consumer.origin&&bind.provider_actual_core===I.configuration.provider.origin&&bind.provider_source_origin===I.configuration.provider.origin);
  check(both,"historical_null_explicitly_resolved",json("consumer/DEPENDENCY_BINDING.json").provider_actual_core===null&&bind.resolves.historical_value===null&&bind.resolves.current_value===I.configuration.provider.origin&&bind.resolves.declared_resolver==="SOURCE_BINDING.json");
  check("provider","no_fictional_standalone_source_pair",api.standalone_source_pair_commit===null&&pub.standalone_source_pair_commit===null&&status.source_pair_commit===null);
  check("provider","current_api_actual_source_and_audit",api.source.commit===I.configuration.provider.origin&&api.audit.commit===I.configuration.provider.origin&&pin(api.source,E.provider_origin_source)&&pin(api.audit,E.provider_origin_audit));
  check("provider","current_api_full_type_and_callers",api.endpoints.length===1&&api.endpoints[0].raw_type===types.provider.publics[0].raw_type&&eq(api.endpoints[0].explicit_arguments,I.configuration.provider.callers));
  check("consumer","new_provider_actual_text_matches_consuming_input",CI.dependencies.width_five_obstruction.content===pSource&&CI.dependencies.width_five_obstruction.audit===pAudit&&CI.dependencies.width_five_obstruction.raw_type===types.provider.publics[0].raw_type);
  check(both,"three_failed_standalone_plans_preserved",seal.failed_standalone_plans.length===3&&eq(seal.failed_standalone_plans.map(x=>x.agent),["R134","R126","Root95"])&&seal.failed_standalone_plans.every(x=>eq(x.request,seal.failed_standalone_plans[0].request)));
  check(both,"failed_R134_request_raw_is_retained",seal.failed_standalone_plans[0].raw.isError===true&&seal.failed_standalone_plans[0].raw.structuredContent.error_code==="NOT_FOUND");
  check(both,"peer_failure_reports_explicitly_attributed",seal.failed_standalone_plans.slice(1).every(x=>x.raw_available_here===false&&typeof x.reported_result==="string"&&x.reported_result.includes("GitHub404/NOT_FOUND")&&x.reported_result.includes("SHA")),"R126 and Root failures are separately attributed reports, not falsely presented as locally held raw API responses.");
  check(both,"actual_receiving_is_substantive_source_publication",I.actual_deltas.receiving.length===28&&I.actual_deltas.receiving.filter(x=>x.status==="added").length===24&&I.actual_deltas.receiving.filter(x=>x.status==="modified").length===4);
  check("consumer","actual_correction_tree_delta",I.actual_deltas.correction.length===10&&I.actual_deltas.correction.filter(x=>x.status==="modified").length===6&&I.actual_deltas.correction.filter(x=>x.status==="added").length===4);
  check(both,"actual_documentary_binding_delta",I.actual_deltas.binding.length===7&&I.actual_deltas.binding.filter(x=>x.status==="modified").length===3&&I.actual_deltas.binding.filter(x=>x.status==="added").length===4);
  const frames=json("provider/FINAL_BINDING_DELTA.json").complete_frames,frameChanges=[];
  for(const frame of frames){const basename=frame.path.split("/").at(-1),before=T["providerdecd/"+basename],after=C["provider/"+basename],actual=I.actual_deltas.binding.find(x=>x.path===frame.path);check(both,"complete_binding_frame_"+basename,frame.before===before.content&&frame.after===after.content&&pin(H(frame.before),frame.before_pin)&&pin(H(frame.after),frame.after_pin)&&actual.before.sha===before.git_blob&&actual.after.sha===after.git_blob);frameChanges.push(...L.leafChanges(JSON.parse(frame.before),JSON.parse(frame.after),basename));}
  check(both,"binding_did_not_modify_source_or_audit",I.actual_deltas.binding.every(x=>!x.path.endsWith(".lean.txt")));
  check(both,"source_review_keeps_current_native_scope",I.actual_deltas.correction.concat(I.actual_deltas.receiving,I.actual_deltas.binding).every(x=>x.path.startsWith(I.prefixes.consumer+"/")||x.path.startsWith(I.prefixes.provider+"/")));
  check(both,"source_native_acceptance_remains_pending",I.native_status==="PENDING"&&status.native_acceptance===false&&bind.native_acceptance===false);
  check(both,"operations_proof_original_native_ref_zero",Object.values(I.operation_limits).every(x=>x===0));
  check(both,"no_independent_discovery_claim",I.contribution_record.independence.includes("no independent-discovery claim")&&I.contribution_record.prior_69_check_draft.includes("Unpublished"));
  check(both,"P196_remains_undecided",I.original196_status==="UNDECIDED");
  const summary=role=>{const rows=checks.filter(x=>x.scope.includes(role));return{checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};};
  return{schema:"p196-joint-1912-history-width-five-independent-checks-v1",consumer:summary("consumer"),provider:summary("provider"),unique_checks:checks.length,unique_checks_passed:checks.filter(x=>x.pass).length,unique_checks_failed:checks.filter(x=>!x.pass).length,shared_checks:checks.filter(x=>x.scope.length===2).length,checks,public_transport:{full_reconstruction:expected,branch_A:A,branch_B:B,field_transports:transports,provider_types:Object.fromEntries(Object.entries(D).map(([k,v])=>[k,v.publics[0].raw_type]))},binding_leaf_changes:frameChanges,author_reproduction:{consumer:cAuthor,provider:pAuthor},operations:I.operation_limits};
}
