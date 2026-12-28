(function reproduceHeadsDiagnosticAuthor(T,H,G){
 const jobs=[
 ["static_verifier","static_inputs","static_checks",(f)=>f(T,H,G),518],
 ["whole_verifier","whole_inputs02","whole_checks02",(f)=>f(JSON.parse(T.whole_inputs02),G),1864],
 ["representation_verifier02","representation_inputs02","representation_checks02",(f)=>f(JSON.parse(T.representation_inputs02),G),2500],
 ["recovery_verifier","recovery_inputs","recovery_checks",(f)=>f(T,H,G),165]
 ];
 const results=jobs.map(([vr,ir,er,run,expected])=>{const got=run(eval(T[vr])),text=JSON.stringify(got,null,2)+"\n";return {verifier:vr,inputs:ir,expected_output:er,expected_checks:expected,actual_passed:got.passes??got.passed,actual_failed:got.failures??got.failed,exact_output_equal:text===T[er],output_pin:G.textPin(text)};});
 return {schema:"p196.heads-diagnostic-collector01-genuine-author-reproduction.v1",status:results.every(r=>r.exact_output_equal&&r.actual_failed===0&&r.actual_passed===r.expected_checks)?"PASS":"FAIL",author_checks_reproduced:results.reduce((n,r)=>n+r.actual_passed,0),independent_review_credit:0,results,execution:"Pure JavaScript verifier/generator evaluation over complete already-read ordinary text only. No Python, collector, compiler, checker or runtime invocation."};
})