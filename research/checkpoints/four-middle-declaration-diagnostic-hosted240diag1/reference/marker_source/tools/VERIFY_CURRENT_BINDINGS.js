function verifyDiagnostic240Bindings(identity52,manifest,closure,inputs,events,expectedProgress,originalSource,originalAudit,currentSourceBody,currentAuditBody,pins,fingerprint,canon){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass});
 check("retained physical identities contain exactly52 unique modules",identity52.objects.length===52&&new Set(identity52.objects.map(x=>x.module)).size===52);
 check("selected accepted carrier and graph sets contain exactly36 identical modules",manifest.objects.length===36&&Object.keys(manifest.accepted_imports).length===36&&closure.topological_order.length===36&&canon(manifest.objects.map(x=>x.module).sort())===canon(Object.keys(manifest.accepted_imports).sort())&&canon(closure.topological_order.slice().sort())===canon(manifest.objects.map(x=>x.module).sort()));
 check("retained carrier rows contain exactly72 original encoded parts",manifest.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 check("retained provider raw byte sum is81937768",manifest.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 check("expected progress template has41 records and3347 UTF8 bytes",events.length===41&&fingerprint(expectedProgress).bytes===3347&&expectedProgress.split("\n").filter(Boolean).length===41);
 check("original resource ceiling600CPU600wall8GiB and750/30 wrapper budget retained",inputs.resources.cpu_seconds===600&&inputs.resources.wall_seconds===600&&inputs.resources.memory_bytes===8589934592&&inputs.runner_budget_seconds===750&&inputs.final_reserve_seconds===30&&inputs.job_minutes===14&&inputs.step_minutes===13);
 check("original source and complete audit equal current exact240 operative source bodies",currentSourceBody===originalSource&&currentAuditBody===originalAudit);
 check("published diagnostic pin and original source8bc1 bind current held exact texts",pins.instrumented_source.git_blob_sha1==="3bd4266476987d0fc840278b6d13752b6a06149e"&&pins.original_source.git_blob_sha1==="8bc1ea9df234dd34f460f7bfb9fd663ff0742e15"&&pins.original_audit.git_blob_sha1==="fc750bfe4e75a970124aa9688e42231a51908825");
 return {schema:"p196-240diag1-new-binding-comparisons-v1",comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,no_prior_suite_reexecution:true};
}
