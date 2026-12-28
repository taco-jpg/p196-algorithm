function validateNative657Recovery(x,H,J){
 const rows=[],eq=(a,b)=>J(a)===J(b),check=(name,pass)=>rows.push({name,pass:!!pass});
 const oldPins=new Map(x.oldBinding.files.map(r=>[r.path,r])),oldPlan=JSON.parse(x.oldPlanText),plan=JSON.parse(x.files["target_plan.json"]);
 for(const[p,s]of Object.entries(x.files)){const pin=oldPins.get(p);if(pin)check("retained-text:"+p,eq(H.id(s),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));}
 check("plan-exact-ce488",H.id(x.files["target_plan.json"]).git_blob==="ce488096b58d8ba07a7baa7d19c88b5f4b64e4d1");
 check("base-commit",plan.base_authority.commit==="68de8fb62c74579d21880de3c8ec83126dc1a29e");
 check("base-tree",plan.base_authority.tree==="e2f5ee02aecfe1a26082cfd98e6d24bbedb14640"&&x.rootTree.sha===plan.base_authority.tree);
 check("actual-old-tree",x.oldTree.sha==="4dda70ac16a0354d57684a2b76f3548e3fa8f518");
 const actual=new Map(x.oldTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 check("old-file-count",actual.size===1412&&x.oldRows.length===1412);
 for(const r of x.oldRows){const a=actual.get(r.path);check("actual-predecessor:"+r.path,!!a&&a.sha===r.git_blob&&a.size===r.bytes&&a.mode===r.mode);}
 check("whole-24-source-count",plan.targets.length===24&&plan.targets.every(t=>typeof x.files[t.source_file]==="string"));
 check("source-counts",plan.targets.reduce((a,t)=>a+t.theorem_body_count,0)===273&&plan.targets.reduce((a,t)=>a+t.expected_audits.length,0)===155&&plan.targets.reduce((a,t)=>a+t.source_bytes,0)===691976);
 check("core707-exact",H.id(x.files["core707.json"]).git_blob==="d8406af1fd87035f59b8d4f5242be8f39fcf1b98");
 check("scope-current-record-pin",H.id(x.files[plan.scope_revision.corrected_source_records_file]).sha256===plan.scope_revision.corrected_source_records_sha256);
 check("scope-root-pin",H.id(x.files[plan.scope_revision.root_scope_file]).sha256===plan.scope_revision.root_scope_sha256);
 check("provider-catalog-pin",H.id(x.files[plan.provider_catalog.file]).sha256===plan.provider_catalog.sha256);
 check("provider-input-pin",H.id(x.files[plan.providers[0].input_manifest_file]).sha256===plan.providers[0].input_manifest_sha256);
 check("accepted-closure-pin",H.id(x.files[plan.authority.closure_file]).sha256===plan.authority.closure_sha256);
 check("workflow-inventory-pin",H.id(x.files[plan.base_authority.inventory_file]).sha256===plan.base_authority.inventory_sha256);
 check("resources-literal",eq(plan.resources,oldPlan.resources));
 check("acceptance-literal",eq(plan.acceptance,oldPlan.acceptance));
 check("prior-11268-durable-report",H.id(x.reportText).git_blob==="54054fad73c561061a9ad4e997c560efddef1ffa");
 check("prior-11268-status",x.oldReport.validation.checks===11268&&x.oldReport.validation.passed===11268&&x.oldReport.validation.failed===0);
 check("prior-binding-exact",H.id(x.bindingText).git_blob==="f1a8136386d2bca86c81479351190092d48cda39");
 check("prior-manifest-exact",H.id(x.manifestText).git_blob==="8b6f14bf40f1c73c50f306de126e8fbaaff6abab");
 check("complete-functions-29",x.functions.length===29&&x.functions.filter(r=>r.literal).length===22);
 for(const r of x.functions){const f=x.oldReport.function_findings.find(v=>v.path===r.path&&v.name===r.name);check("function-before-after:"+r.path+":"+r.name,!!f&&eq(H.id(r.before),f.before)&&eq(H.id(r.after),f.after));}
 for(const[p,d]of Object.entries(x.deltas)){const a=x.templates[p],b=x.files["history/native656/"+p];let fw=b,bw=a;for(const e of [...d.edits].reverse()){if(fw.slice(e.before_offset,e.before_offset+e.before.length)!==e.before||bw.slice(e.after_offset,e.after_offset+e.after.length)!==e.after)throw Error("Delta interval");fw=fw.slice(0,e.before_offset)+e.after+fw.slice(e.before_offset+e.before.length);bw=bw.slice(0,e.after_offset)+e.before+bw.slice(e.after_offset+e.after.length);}check("complete-inverse:"+p,fw===a&&bw===b);}
 check("exact-numeric-record",H.id(x.files["preparation/native657_numeric_tokens.json"]).git_blob==="d49d00e3a68b5f8b1f1193fbaf4546357b7cd966");
 check("workflow-label-history",H.id(x.files["history/native657_unsealed_workflow_label_correction.json"]).git_blob==="d756ff45e169fbdcf7442bad8687e27b6f55321b");
 check("strict-verifier-literal",x.functions.find(r=>r.name==="verify_success").literal===true);
 check("provider-unmodified",x.providerSource.git_blob==="e29990b072fa0ed3c320e2c8875b9fc21e24b4d6");
 check("provider-exact-nine-parts",x.providerRecovery.full_parts_exact&&x.providerRecovery.files===76&&x.providerRecovery.whole.git_blob==="768d09be052f96b02330e30c337b9cd5a7bf092a");
 return{schema:"p196-native657-post-reset-custody-validation/v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,prior11268_checks_adopted_not_rerun:true,prior_unsealed_detailed_array_lost:true,source_or_provider_review_repeated:false,compiler_checker_provider_host_original_calls:0};
}