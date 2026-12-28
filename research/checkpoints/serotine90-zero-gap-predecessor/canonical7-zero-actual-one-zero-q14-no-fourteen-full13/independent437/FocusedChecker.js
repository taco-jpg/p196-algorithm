function reviewActualNoFourteenFocused437(I,U){
 const checks=[],rec=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const ob=(id,pass)=>checks.push({id,pass:!!pass});
 const auth=(w,id)=>ob(id,rec(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record));
 for(const k of ["correction","first_result","parent_closure","parent_review"])auth(I[k],"whole."+k);
 const C=JSON.parse(I.correction.body),F=JSON.parse(I.first_result.body),P=JSON.parse(I.parent_closure.body),R=JSON.parse(I.parent_review.body);
 auth(C.before,"whole.before_checker");auth(C.after,"whole.after_checker");
 ob("first.outcome",F.check_count===505&&F.passed===504&&F.failures.length===1&&F.errors.length===0);
 ob("first.sole_failed_id",F.failures[0].id==="late.parent514");
 ob("first.selected_source",rec(F.selected.source,I.selected.source)&&rec(F.selected.audit,I.selected.audit));
 ob("correction.exact_old",C.removed==="pc.effective_failures===0");
 ob("correction.exact_new",C.inserted==="Array.isArray(pc.effective_failures)&&pc.effective_failures.length===0");
 ob("correction.position",C.before.body.slice(C.position,C.position+C.removed.length)===C.removed);
 const forward=C.before.body.slice(0,C.position)+C.inserted+C.before.body.slice(C.position+C.removed.length);
 ob("correction.forward",forward===C.after.body);
 const reverse=C.after.body.slice(0,C.position)+C.removed+C.after.body.slice(C.position+C.inserted.length);
 ob("correction.reverse",reverse===C.before.body);
 ob("correction.first_result_join",rec(C.first_result,I.first_result.record));
 ob("parent.selected_source",rec(P.selected.source,R.selected.source)&&rec(P.selected.audit,R.selected.audit));
 ob("parent.exact_closed_pin",I.parent_closure.record.computed_git_blob==="5de22dfe844f25bd9b0bcb4c1b1e605b4e0478aa");
 ob("late.parent514",P.effective_original_observations===514&&P.effective_passed===514&&Array.isArray(P.effective_failures)&&P.effective_failures.length===0);
 ob("parent.history_retained",P.first_full_pass_claim===false&&P.corrected_full_invocations===0&&P.whole_main_replays===0);
 ob("whole_uninvoked",C.corrected_whole_invocations===0&&C.whole_main_replays===0);
 ob("source_unchanged",C.selected_source_changes===0&&C.selected_audit_changes===0);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-independent437-actual13-no-fourteen-focused-correction-result-v1",status:failures.length?"FAILED_FOCUSED_SOURCE_CORRECTION":"PASS_FOCUSED_SOURCE_CORRECTION_NATIVE_UNRUN",checks,passed:checks.length-failures.length,failures,corrected_original_observation:"late.parent514",original_observations_resolved:1,additional_delta_observations:checks.length-1,whole_main_replays:0,corrected_whole_invocations:0,source_changes:0,native_result:null,check_count:checks.length};
}
