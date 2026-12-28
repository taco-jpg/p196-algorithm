function checkQX14ReviewerDelimiterCorrection437(I,U){
 const checks=[],req=(name,pass)=>checks.push({name,pass:!!pass});
 const identity=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 for(const[k,w]of Object.entries(I.documents))req("document."+k,same(identity(w.body),w.record));
 const M=JSON.parse(I.documents.main_input.body),A=JSON.parse(M.documents.author_input.body),old=JSON.parse(I.documents.main_result.body),inv=JSON.parse(I.documents.inverse.body);
 req("main.fixed_input",I.documents.main_input.record.computed_git_blob==="b0935e360396fd0b6c567143c6ea1ae5f20730ef");
 req("main.fixed_checker",I.documents.original_main_checker.record.computed_git_blob==="b238257d9928a0892790c72f7a246052b7d60d00");
 req("main.fixed_result",I.documents.main_result.record.computed_git_blob==="610fb3999ee9720695761e7d1aede2cf38d145bc");
 req("main.complete_first_outcome",old.check_count===293&&old.passed===281&&old.failed.length===12&&old.checks.filter(x=>x.pass).length===281);
 req("delta.one_position",inv.pair_count===1&&inv.stage_count===1&&inv.position_count===1&&Object.keys(inv.pool).length===2);
 const stage=inv.stages[0],before=I.documents.original_main_checker.body,after=I.documents.corrected_main_checker.body,pos=stage.position_utf16;
 req("delta.full_before_after",inv.pool[stage.before_record.computed_git_blob].body===before&&inv.pool[stage.after_record.computed_git_blob].body===after&&same(identity(before),stage.before_record)&&same(identity(after),stage.after_record));
 req("delta.forward",before.slice(pos,pos+stage.before_text.length)===stage.before_text&&before.slice(0,pos)+stage.after_text+before.slice(pos+stage.before_text.length)===after);
 req("delta.reverse",after.slice(pos,pos+stage.after_text.length)===stage.after_text&&after.slice(0,pos)+stage.before_text+after.slice(pos+stage.after_text.length)===before);
 const expectedBefore='req("copy."+copy.name,span(S,copy.name).trim()+"\\n"===copy.body&&span(donor.body,copy.name).trim()+"\\n"===copy.body);';
 const expectedAfter='req("copy."+copy.name,span(S,copy.name)===copy.body&&span(donor.body,copy.name)===copy.body);';
 req("delta.only_copy_predicate",stage.before_text===expectedBefore&&stage.after_text===expectedAfter);
 const FC=JSON.parse(A.pool["267605d99a21912473cc8b47188554a0fbbe5309"].body);
 const names=FC.copied_declarations.map(x=>"copy."+x.name);
 req("delta.exact_failed_name_set",names.length===12&&JSON.stringify(old.failed.map(x=>x.name))===JSON.stringify(names));
 const span=Function("return ("+M.documents.span_parser.body+")")();
 const source=A.pool["5709793f8f278e434a5fb4bb9a82e0651c4b0cc4"].body;
 const selected=M.selected;
 req("selected.source_audit_unchanged",selected.source.computed_git_blob==="5709793f8f278e434a5fb4bb9a82e0651c4b0cc4"&&selected.audit.computed_git_blob==="c26996f1e7b002a54d8ce9064544f08cf1718b91");
 req("span.literal_closed_parser",M.documents.span_parser.record.computed_git_blob==="432f5219f7ef5286d15bab731573bf3c8a0eb84c");
 for(const copy of FC.copied_declarations){
   const pin=typeof copy.donor==="string"?copy.donor:copy.donor.computed_git_blob;
   const selectedBody=span(source,copy.name),donorBody=span(A.pool[pin].body,copy.name);
   req("resolved.copy."+copy.name,selectedBody===copy.body&&donorBody===copy.body&&!copy.body.endsWith("\n"));
 }
 req("reuse.281_closed_observations",I.unchanged_successes_reused===281&&I.main_reinvocations===0&&I.corrected_whole_checker_invocations===0);
 req("scope.no_selected_edit_or_native",I.selected_source_edits===0&&Object.values(I.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-independent437-qx14-focused-delimiter-checks-v1",status:failed.length?"FAIL_FOCUSED_SOURCE_ONLY":"PASS_FOCUSED_REVIEWER_DELIMITER_CORRECTION_SOURCE_ONLY",checks,failed,passed:checks.length-failed.length,main_result:I.documents.main_result.record,source:selected.source,audit:selected.audit,resolved_original_observations:failed.length===0?12:0,unchanged_original_observations_reused:281,effective_original_observations:failed.length===0?293:null,whole_comparison_rerun:false,qualification:"Only the one reviewer copy-boundary predicate and its12 affected observations are checked here. The281 prior successful observations are reused. No Lean source edit, native execution or ancestor gate replay.",check_count:checks.length};
}