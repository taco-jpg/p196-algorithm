function independentlyReviewS11HelperCorrection437(I,U){
"use strict";const observations=[];const check=(name,pass)=>observations.push({name,pass:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const clean=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256});const h=s=>U.rawIdentity(U.utf8Encode(s,33554432));
try{
 for(const role of ["first_checks","first_execution","correction","source","audit","helper_original","helper_corrected","helper_correction","parser"])check("identity:"+role,eq(h(I[role].body),clean(I[role].record)));
 check("source-fixed",I.source.record.computed_git_blob==="7f4e68c2aa90a8e80c0497c88d619026e7bea9d5");
 check("audit-fixed",I.audit.record.computed_git_blob==="61ea41cbbc0e8f9e808d281dbe0ba730973c5b57");
 check("input-fixed",I.original_input_record.computed_git_blob==="08c7fcd7bebc888ce0926ead1ea05360075b68aa");
 const F=JSON.parse(I.first_checks.body),C=JSON.parse(I.correction.body),R=JSON.parse(I.first_execution.body),H=JSON.parse(I.helper_correction.body);
 check("first-outcome-retained",F.status==="FAIL"&&F.count===527&&F.passed===526&&F.failed===1);
 check("sole-original-failure",F.failures.length===1&&F.failures[0].name==="corrected-helper-draft-used");
 check("first-checker-binding",R.checker.computed_git_blob===I.selected_checker.computed_git_blob&&R.result.computed_git_blob===I.first_checks.record.computed_git_blob);
 check("before-checker-identity",eq(h(C.before.body),clean(C.before.record))&&C.before.record.computed_git_blob===I.selected_checker.computed_git_blob);
 check("after-checker-identity",eq(h(C.after.body),clean(C.after.record))&&C.after.record.computed_git_blob===I.corrected_checker.computed_git_blob);
 check("exact-one-span",C.positions.length===1);
 const z=C.positions[0];check("old-span-exact",C.before.body.slice(z.before_start,z.before_start+z.removed.length)===z.removed);
 check("forward-exact",C.before.body.slice(0,z.before_start)+z.inserted+C.before.body.slice(z.before_start+z.removed.length)===C.after.body);
 check("reverse-exact",C.after.body.slice(0,z.after_start)+z.removed+C.after.body.slice(z.after_start+z.inserted.length)===C.before.body);
 check("corrected-whole-uninvoked",C.corrected_whole_invocations===0&&I.operations.whole_replay===0);
 check("original-semantic-history-kept",H.before.computed_git_blob===I.helper_original.record.computed_git_blob&&H.after.computed_git_blob===I.helper_corrected.record.computed_git_blob&&H.first_complete_pair_created===false);
 const P=Function(I.parser.body+";return parseDH16Declaration;")();
 check("twenty-names",I.helper_names.length===20&&new Set(I.helper_names).size===20);
 let all=true;for(const name of I.helper_names){const a=P(I.helper_corrected.body,name).declaration,b=P(I.source.body,name).declaration,pass=a===b;check("complete-helper-equality:"+name,pass);all=all&&pass;}
 check("resolved-original-observation",all);
 check("all526-passes-retained",F.observations.filter(o=>o.pass).length===526);
 check("no-selected-edits",C.source_changes===0&&C.audit_changes===0&&I.operations.source_edits===0&&I.operations.audit_edits===0);
 check("no-prohibited-execution",I.operations.author_replay===0&&I.operations.ancestor_replay===0&&I.operations.lean===0&&I.operations.native===0);
 const failed=observations.filter(o=>!o.pass);return{schema:"p196-s11-following-independent437-helper-focused-checks-v1",status:failed.length?"FAIL":"PASS",count:observations.length,passed:observations.length-failed.length,failed:failed.length,observations,failures:failed,resolved_original_observation:{name:"corrected-helper-draft-used",pass:all},effective_original_observations:527,retained_original_passes:526,corrected_whole_invocations:0,source_edits:0,audit_edits:0,lean:0,native:0};
}catch(e){return{schema:"p196-s11-following-independent437-helper-focused-checks-v1",status:"ERROR",count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,observations,error:{name:e.name,message:e.message,stack:String(e.stack)},prefix_returned:true};}
}
