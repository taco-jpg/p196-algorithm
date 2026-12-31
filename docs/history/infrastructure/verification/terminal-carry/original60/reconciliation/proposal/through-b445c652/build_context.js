function buildOriginal60Context(){
 const ctx={expected:{manifest:load("receipt60/actual/manifest").identity,publication:load("receipt60/actual/publication").identity,file_index:load("receipt60/actual/index").identity,recovery_summary:load("receipt60/actual/recovery_summary").identity,non_audit_stdout_reviews:(load("receipt60/actual/root_warning_reviews")||[]).map(x=>x.identity)},files:{},non_audit_stdout_reviews:load("receipt60/actual/root_warning_reviews")||[]};
 for(const n of ["selection","registry","ledger","canonical59","adoption59","root_recovery_activation"])ctx[n]={raw:load("receipt60/"+n+"_raw"),identity:load("receipt60/"+n+"_pin"),parsed:load("receipt60/"+n+"_data")};
 for(const n of ["publication","index","recovery_summary"])ctx[n]=load("receipt60/actual/"+n);
 for(const path of load("receipt60/actual/manual_text_plan").paths)ctx.files[path]=load("receipt60/actual/files/"+path);
 return ctx;
}