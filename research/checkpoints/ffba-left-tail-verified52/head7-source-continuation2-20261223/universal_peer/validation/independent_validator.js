function validate(I,H){
 const rows=[]; const check=(name,value)=>rows.push({name,pass:!!value});
 const s=I.subject.text;
 check("subject_sha256",H.sha256(s)==="40416f6ce26a5497098b3c9631c837f101b31e932401b703efbcf3750f05b648");
 check("subject_git_blob",H.gitBlobOfText(s,H.utf8)==="25d899c689f2f5bbbc99d62e4be16a823dc7b586");
 check("subject_bytes",H.utf8(s).length===3898);
 check("four_bodies",(s.match(/^(?:private )?theorem /gm)||[]).length===4);
 check("two_public_audits",(s.match(/^#print axioms /gm)||[]).length===2);
 check("exact_two_imports",JSON.stringify(I.imports.subject_normalized)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineExclusion","P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoHeadRows"]));
 check("no_new_private_alias",!s.includes("mkPrivateName"));
 check("no_axiom_or_placeholder",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(H.stripLeanCommentsAndStrings(s)));
 check("autoImplicit_false",s.includes("set_option autoImplicit false"));
 check("async_false",s.includes("set_option Elab.async false"));
 check("heartbeat_limit_unchanged",s.includes("set_option maxHeartbeats 4000000"));
 check("recursion_limit_unchanged",s.includes("set_option maxRecDepth 10000"));
 for(const b of I.bindings){
   const v=I.sources[b.key];
   check("full_source_sha:"+b.key,H.sha256(v.text)===b.sha256);
   check("full_source_git:"+b.key,H.gitBlobOfText(v.text,H.utf8)===b.git_blob);
   check("full_source_bytes:"+b.key,H.utf8(v.text).length===b.bytes);
 }
 for(const c of I.project){
   const v=I.sources[c.supplier];
   check("project_contract_complete:"+c.name,!!v&&v.text.includes(c.text));
   check("project_contract_hash:"+c.name,H.sha256(c.text)===c.sha256);
   check("project_contract_binding:"+c.name,!!v&&v.sha256===c.source_sha256&&v.git_blob===c.source_git_blob);
 }
 for(const c of I.standard){
   check("standard_complete:"+c.name,I.sources.list_basic.text.includes(c.text));
   check("standard_hash:"+c.name,H.sha256(c.text)===c.sha256);
 }
 check("head7_scalar_row_exact",I.project.find(c=>c.name==="FortyNineFiftyTwoRows").text.includes("(a=7 ∧ q=0 ∧ b=15 ∧ c=7 ∧ k=1 ∧ e=15)"));
 check("empty_tail_case_present",s.includes("change 0=9 at hHead"));
 check("true_quotient_present",s.includes("(9+exitCarry R.reverse 0)/10=0"));
 check("whole_reverse_rewrite_present",s.includes("[List.reverse_cons,exit_append,exitCarry]"));
 check("actual_double_tail",s.includes("nine_head_zero_following (Q 49).tail h9 hHeads.1"));
 check("raw_same_word_call",s.includes("phase49_nine_same_j_complete Q h4952.1 h5153"));
 check("same_word_actual_arguments",s.includes("h7 hHeads.2.1 hHeads.2.2.1 hHeads.2.2.2.1 h9 hFollowing"));
 check("existing_fiftyfive_call",s.includes("two_same_j_fiftyfive_sources Q hSame h5455"));
 check("existing_sixty_call",s.includes("two_fiftyfive_sixty_sources Q hFiftyFive.2 hRows60"));
 check("existing_obstruction_call",s.includes("nine_sixty_words_impossible Q hSame hSixty.2 h5455 hRows60"));
 check("early_complete_literal",I.preservation.early_literal);
 check("late_complete_literal",I.preservation.late_literal);
 check("early_four_fields",I.preservation.full_early_fields.length===4);
 check("late_six_fields",I.preservation.full_late_fields.length===6);
 check("both_original_records_returned",I.preservation.exact_constructor);
 check("only_Q_and_returning_binders",I.preservation.exact_binders);
 check("exact_universal_projection_call",s.includes("actual_seven_nine_records_impossible Q hEarly.2.2.2\n    hEarly.2.2.1 hLate.2.2.2.1 hLate.2.2.2.2.2 h7 h9"));
 check("append_only_conclusion",I.preservation.target_parts[2].replace(/\s+/g,"")==="((Q49).headD0=7→(Q49).tail.headD0≠9)");
 check("no_K_branch_binders",!/\((?:hsix|hp|hk7|hrow12|hk3|hk2)\s*:/.test(s));
 check("current_core623",I.authority.accepted_count===623&&I.authority.pairs_count===623&&I.authority.sha256==="b12c0801401178fa3430f0ce68a412aa37253e2f06060d3e6fd0cd130fa7b9e6");
 for(const [key,module]of Object.entries({head_rows:"RootEightPhaseFortyNineFiftyTwoHeadRows",full_5153:"RootEightPhaseFiftyOneFiftyThreeComplete",trace_exit:"TraceExit",neutral:"NeutralRunInverse",carry_separation:"CarrySeparation"})){
  const a=I.authority.matches[module];
  check("exact_accepted_tuple:"+key,a.length===1&&a[0].source_sha256===I.sources[key].sha256);
 }
 for(const n of ["RootEightPhaseFortyThreeTwoSixty","RootEightPhaseFortyThreeTwoSameJ","RootEightPhaseFortyThreeTwoFiftyFive","RootEightPhaseFortyNineSevenNineExclusion"])
  check("pending_not_accepted:"+n,I.authority.matches[n].length===0);
 check("root_obstruction_peer_report_sha",H.sha256(I.adopted.report.text)==="e98aec3b8f14d877b5d0216c1ae86ffaa448cfc02260e235adbc8fe077c16bcd");
 check("root_obstruction_peer_subject",JSON.parse(I.adopted.report.text).subject.sha256===I.sources.exclusion.sha256);
 check("root_obstruction_peer_complete",JSON.parse(I.adopted.report.text).body_findings.length===17&&JSON.parse(I.adopted.report.text).validation.data_checks===155);
 check("root_obstruction_peer_map",I.adopted.map.git_blob==="938bd7d4a55073dc112c9e71d9eacb4a1e7bdd22"&&I.adopted.map.sha256==="8235f6df5a5cdcf311ed0aa93e71c000e6d8b643ccb7592767fe72fd11a0f543"&&I.adopted.exact_report_keys.includes("review.json"));
 check("newline_only_custody",I.before.text===s+"\n");
 check("four_complete_body_findings",I.findings.length===4&&I.findings.every(r=>r.status==="PASS_FULL_BODY"));
 return {status:rows.every(r=>r.pass)?"PASS":"FAIL",checks:rows.length,failed:rows.filter(r=>!r.pass),results:rows,method:"Static source, full-contract, metadata and exact parent-preservation checks only. No proof engine or scalar enumeration."};
}
