function verifyFiniteCopyDelta(input){
 const {baseline,revised,audit,edits,failure,diagnostic}=input;
 const checks=[];const check=(id,pass)=>checks.push({id,pass:Boolean(pass)});
 const declarations=s=>{const matches=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)];return matches.map((m,i)=>({name:m[1],text:s.slice(m.index,i+1<matches.length?matches[i+1].index:s.length)}));};
 const before=declarations(baseline),after=declarations(revised),oldMap=Object.fromEntries(before.map(x=>[x.name,x.text])),newMap=Object.fromEntries(after.map(x=>[x.name,x.text]));
 check("exactly_two_replacements",edits.length===2);
 let forward=baseline;
 for(const edit of edits){check(edit.id+"_unique_old_occurrence",forward.split(edit.old).length===2);forward=forward.replace(edit.old,edit.new);}
 check("forward_substitution_equals_complete_revised_source",forward===revised);
 let inverse=revised;
 for(const edit of [...edits].reverse()){check(edit.id+"_unique_new_occurrence",inverse.split(edit.new).length===2);inverse=inverse.replace(edit.new,edit.old);}
 check("inverse_substitution_recovers_complete_original_source",inverse===baseline);
 check("declaration_names_and_order_preserved",JSON.stringify(before.map(x=>x.name))===JSON.stringify(after.map(x=>x.name)));
 for(const item of before)check("unchanged_declaration_type_"+item.name,item.text.slice(0,item.text.indexOf(":="))===newMap[item.name]?.slice(0,newMap[item.name].indexOf(":=")));
 for(const item of before.filter(x=>!["copied_palindrome","copied_column_high"].includes(x.name)))check("byte_identical_declaration_"+item.name,item.text===newMap[item.name]);
 check("header_import_options_namespace_unchanged",baseline.slice(0,baseline.indexOf("def copiedDigits"))===revised.slice(0,revised.indexOf("def copiedDigits")));
 const publicType=s=>s.slice(s.indexOf("theorem finite_history_copy")+"theorem finite_history_copy".length,s.indexOf(":= by",s.indexOf("theorem finite_history_copy"))).trim();
 const auditType=audit.slice(audit.indexOf("example")+"example".length,audit.indexOf(":= by",audit.indexOf("example"))).trim();
 check("full_public_type_unchanged",publicType(baseline)===publicType(revised));
 check("full_imported_audit_type_equals_public_type",auditType===publicType(revised));
 check("single_public_theorem",([...revised.matchAll(/^theorem /gm)]).length===1);
 check("exact_successor_positive_term",newMap.copied_palindrome.includes("Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (10 ^ M)) h"));
 check("normalized_strict_bound_precedes_original_simplification",newMap.copied_column_high.includes("  have h₂ : M + L - 1 - i < L := by omega\n  have h₃ : M + L - 1 - i = L - 1 - (i - M) := by omega\n  rw [h₃] at h₂\n  simp only [columnSum, reflected, copiedDigits, if_neg h₀, if_neg h₁, if_pos h₂, h₃]"));
 check("high_column_true_index_hypotheses_preserved",newMap.copied_column_high.includes("(hLM : L ≤ M) (hMi : M ≤ i) (hi : i < M + L)"));
 check("source_contains_no_holes_unjustified_axioms_or_unsafe_primitives",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(revised));
 check("audit_contains_no_holes_unjustified_axioms_or_unsafe_primitives",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(audit));
 check("no_linter_suppression",!/set_option\s+linter/.test(revised));
 check("full_audit_endpoint_preserved",audit.includes("#print axioms P196.Actual196NongrowthAdjacency.FiniteSeparatedCopy.finite_history_copy"));
 check("measured_failure_identity",failure.run_id===51884843362&&failure.job_id===160412497804);
 check("measured_failure_not_accepted",failure.status==="ORIGINAL_FAILURE_NO_ACCEPTANCE"&&failure.transcript_review.accepted_module_count===0&&failure.transcript_review.accepted_endpoint_count===0);
 check("only_first_copy_compile_attempted",failure.transcript_review.stages.length===1&&failure.transcript_review.stages[0].module==="P196.Actual196NongrowthAdjacency.FiniteSeparatedCopy"&&failure.transcript_review.stages[0].status==="FAILED");
 check("original_failure_has_exactly_two_error_locations",failure.source_error_lines.length===2&&failure.source_error_lines[0].includes(":149:40:")&&failure.source_error_lines[1].includes(":172:72:"));
 check("published_diagnostic_matches_two_repairs",diagnostic.includes("omega could not prove the goal")&&diagnostic.includes("if L - 1 - (i - M) < L then"));
 check("original_family_object_absent",failure.transcript_review.stages[0].object_hashes_after["P196.Actual196NongrowthAdjacency.SevenAncestorUnboundedCentralFamily"]===null);
 check("original_copy_object_absent",failure.transcript_review.stages[0].object_hashes_after["P196.Actual196NongrowthAdjacency.FiniteSeparatedCopy"]===null);
 check("failure_carries_actual_original_source_sha",failure.transcript_review.stages[0].source_hashes_before["P196.Actual196NongrowthAdjacency.FiniteSeparatedCopy"]==="836a05a121c347de08b695ed62a3d56c8271038216384b355eca20eb0bb92606");
 return{schema:"p196-finite-copy-two-proof-repair-author-checks-v1",status:"SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"These are complete-source delta/API/failure-binding checks. They do not perform Lean elaboration or establish native acceptance."};
}
