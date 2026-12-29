function inspectHostedRebind(I,H) {
 const c=[],ck=(name,pass,detail)=>c.push({name,pass:!!pass,detail}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function apply(s,ps,reverse){let v=s;for(const p of reverse?[...ps].reverse():ps){const a=reverse?p.after:p.before,b=reverse?p.before:p.after;if(v.split(a).length!==p.count+1)throw Error(p.label);v=v.split(a).join(b);}return v;}
 const M0=JSON.parse(I.manifest.original.body),M1=JSON.parse(I.manifest.selected.body),C0=JSON.parse(I.cache.original.body),C1=JSON.parse(I.cache.selected.body);
 ck("whole_body_hashes",["runner","manifest","workflow","cache"].every(k=>["original","selected"].every(j=>{const z=H(I[k][j].body),p=I[k][j].identity;return z.git_blob===p.git_blob&&z.sha256===p.sha256&&z.bytes===p.bytes;})),"Eight full original/selected control bodies.");
 ck("runner_exact_two_forward_constants",I.runner_patches.length===2&&apply(I.runner.original.body,I.runner_patches,false)===I.runner.selected.body,"Only source and manifest pin constants.");
 ck("runner_exact_inverse",apply(I.runner.selected.body,I.runner_patches,true)===I.runner.original.body,"Exact reviewed original control recovered.");
 ck("complete_executable_body_literal",I.runner.original.body.slice(I.runner.original.body.indexOf("def now():"))===I.runner.selected.body.slice(I.runner.selected.body.indexOf("def now():")),"All helpers, admission, setup, native dispatch, final checks and failure handling unchanged.");
 ck("workflow_exact_three_forward_hashes",I.workflow_patches.length===3&&apply(I.workflow.original.body,I.workflow_patches,false)===I.workflow.selected.body,"Only runner/manifest/cache authentication values.");
 ck("workflow_exact_inverse",apply(I.workflow.selected.body,I.workflow_patches,true)===I.workflow.original.body,"Permissions, trigger, authentication, artifact and action routes unchanged.");
 const expectedC=JSON.parse(I.cache.original.body);expectedC.entries[0]={...I.selected_source.identity,labels:C0.entries[0].labels,path:I.selected_source.identity.git_blob+".txt"};
 ck("cache_exact_source_entry_rebind",same(expectedC,C1)&&C1.entries.length===4,"Other three cache entries and every label remain exact.");
 const expectedM=JSON.parse(I.manifest.original.body);expectedM.target.source=I.selected_source.identity;expectedM.input_cache.index=H(I.cache.selected.body);
 ck("manifest_exact_two_identity_rebinds",same(expectedM,M1),"No target/module/audit/endpoint/provider/runtime/resource changes.");
 ck("exact_new_source_and_manifest_guards",I.runner.selected.body.includes('EXPECTED_MANIFEST = "'+H(I.manifest.selected.body).git_blob+'"')&&I.runner.selected.body.includes('"'+I.selected_source.identity.git_blob+'"'),"Runtime guards bind selected immutable values.");
 ck("workflow_binds_selected_controls",["runner","manifest","cache"].every(k=>I.workflow.selected.body.includes(H(I[k].selected.body).git_blob)),"Exact selected hashes.");
 ck("new_source_exact_one_line_patch",I.original_source.body.replace("  · rw [hA]\n    decide\n","  · rw [hA]\n")===I.selected_source.body&&I.original_source.identity.bytes-I.selected_source.identity.bytes===11,"Measured redundant decide only; prior proof peer retained.");
 ck("full_audit_and_existing_driver_literal",M1.target.audit.git_blob===I.full_audit.identity.git_blob&&I.full_audit.identity.git_blob==="52b60ee25f238017476e953d75ccc6d92edcca69"&&H(I.existing_driver[2]).git_blob===M1.driver.identity.git_blob&&M1.driver.identity.git_blob==="4d3d5a3e835caa1521d575ae812e5a874f4362e7","No gate driver or audit edit.");
 ck("single_foundation_provider_and_original_donor_literal",same(M0.providers,M1.providers)&&M1.providers.length===1&&same(M0.donor,M1.donor)&&same(M0.checker,M1.checker)&&same(M0.runtime_pins,M1.runtime_pins),"No accepted provider rebuild/replay or new donor.");
 ck("original_limits_and_unknown_result_literal",same(M0.limits,M1.limits)&&same(M0.allowed_axioms,M1.allowed_axioms)&&same(M0.previous_local_attempt,M1.previous_local_attempt),"Original caps, allowed axioms and G15Local525 UNKNOWN preserved.");
 ck("no_review_execution",I.native_calls===0&&I.parser_calls===0,"Data-only exact identity comparison, no controller/native/activation.");
 return{schema:"p196.hosted-singleton-source-rebind-first.v1",checks:c,passed:c.filter(x=>x.pass).length,total:c.length,pass:c.every(x=>x.pass),native_calls:0,parser_calls:0};
}
