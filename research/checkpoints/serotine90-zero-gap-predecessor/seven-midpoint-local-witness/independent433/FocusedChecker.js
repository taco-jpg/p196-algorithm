function checkLocalWitnessAuthorStatus433(I){
 const C=JSON.parse(I.pool[I.roles.author_checks].body);
 const pass=C.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&C.count===27&&C.passed===27&&I.review_plan.author27_replay===0;
 return{schema:"p196.focused-source-checks.seven-midpoint-local-witness.433.v1",status:pass?"PASS":"FAIL",total:1,passed:pass?1:0,failed:pass?[]:["saved_author_history"],observations:[{id:"saved_author_history",pass,evidence:"The original qualified source-only status is retained literally; all other operands are unchanged."}],whole_replay:0,added_controls:0,native:0,author_replays:0,model_replays:0,numeric_trace_replays:0};
}
