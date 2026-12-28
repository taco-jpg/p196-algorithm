(function verifyLeading716Freeze(X,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail?{detail}:{})});if(!pass)throw Error(name);};
 const f=X.freeze,p=X.plan,c=X.commit,m="P196.NeutralNineCap.EightBulkSevenSixteenSecondCover",t=p.modules[m],s=p.seven_sixteen_crop623_staging;
 ck("exact emitted local source commit",f.source_commit==="7ee52f9cf4c1f29f625b00b82fbf56303778e896"&&c.source_commit===f.source_commit);
 ck("exact emitted local source tree",f.source_tree==="55e52d0c429a108362ebbc3e7a81e23a44f4fad8"&&c.source_tree===f.source_tree);
 ck("local source identity uncompiled and no remote ref",c.status==="LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED"&&c.remote_ref_mutations===0);
 const sp=G.textPin(X.source);ck("exact source already independently reviewed",sp.git_blob==="76b791928420da65d0c71833a24d3f37854634e5"&&sp.bytes===16878&&eq(sp,X.genuine.source)&&X.genuine.compiled===false);
 ck("emitted plan exact source bytes",t.sha256===sp.sha256&&t.bytes===sp.bytes);
 ck("one selected module and two unchanged named endpoints",eq(p.target_order,[m])&&Object.keys(p.modules).length===1&&eq(t.endpoints,["NeutralNineCap.EightBulkSevenSixteenSecondCover.returning_phase_eight_seven_sixteen_second_profile","NeutralNineCap.EightBulkSevenSixteenSecondCover.returning_phase_eight_seven_sixteen_second_cover"]));
 ck("actual plan digest bound by freeze",f.source_plan.sha256===G.textPin(X.planText).sha256&&f.source_plan.bytes===G.textPin(X.planText).bytes&&f.source_input_plan_sha256===f.source_plan.sha256);
 ck("same actual Crop623 input",eq(f.actual_input,p.native_input)&&f.actual_input.pairs===623&&f.actual_input.modules_sha256==="958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c");
 ck("exact complete map623",Object.keys(X.map).length===623&&G.textPin(X.mapText).git_blob==="7381d875a11e393d1f8d9784acedc30916167d6c"&&!Object.hasOwn(X.map,m));
 ck("current reviewed101 records equal original101 records",eq(X.current.records,X.required.records)&&Object.keys(X.current.records).length===101);
 for(const [name,r]of Object.entries(X.current.records))ck("accepted supplier exact "+name,eq(r,X.map[name]));
 const seen=new Set(),active=new Set();function visit(name){if(!name.startsWith("P196."))return;ck("accepted import exists "+name,!!X.map[name]);if(seen.has(name))return;ck("acyclic accepted import "+name,!active.has(name));active.add(name);for(const a of X.map[name].imports||[])visit(a);active.delete(name);seen.add(name);}
 for(const a of t.imports)visit(a);ck("exact101 dependency closure",seen.size===101&&eq([...seen].sort(),Object.keys(X.current.records).sort()));
 ck("staging uses same101 closure",s.accepted_dependency_count===101&&s.original_dependency_count===100&&s.accepted_crop_count===1&&eq([...s.accepted_dependency_names].sort(),[...seen].sort()));
 ck("no pending or cohort supplier",s.pending_external_source_dependencies.length===0&&s.same_cohort_imports.length===0);
 ck("phase retains exact freeze receipt",Object.entries(f).every(([k,v])=>eq(v,X.phase[k])));
 ck("complete changed manifest exact",G.textPin(X.changedText).sha256===f.changed_files_sha256);
 ck("exact zero-proof source validation",G.textPin(X.validationText).sha256===f.source_validation_sha256&&X.validation.builds===0&&X.validation.replays===0&&X.validation.axiom_audits===0);
 ck("actual staging identity",G.textPin(X.stagingText).sha256===f.staging_review_sha256&&X.staging.accepted_dependency_count===101&&!X.staging.compiler_invoked&&!X.staging.checker_invoked&&!X.staging.new_acceptance_claimed);
 ck("all target source leaves bound to actual original output",X.publication.files.some(r=>r.path.endsWith("/freeze/changed_files/"+t.path)&&r.git_blob_sha===sp.git_blob&&r.bytes===sp.bytes&&r.sha256===sp.sha256));
 ck("opaque bundle metadata bound",X.bundle.git_blob_sha==="61e443c92009bc46fa2339ab50e3ba38eb5f14e2"&&X.bundle.bytes===5373076&&X.bundle.sha256===f.bundle.sha256&&f.bundle.bytes===X.bundle.bytes);
 ck("actual output artifact receipt",X.upload.ACTUAL_ARTIFACT_ID==="18018041438"&&X.upload.ACTUAL_ARTIFACT_DIGEST==="942ece46ce8103d18335ea0b0a9e33dfb8e538d20405b8ac3307b11fe4216418"&&X.upload.ARCHIVE_OUTCOME==="success"&&X.upload.FREEZE_OUTCOME==="success");
 ck("same successful original collector identity",X.publication.publisher_commit==="57b704b9c8e7c30bc8e6a7a6e19c27a2ff6e7d5e"&&X.publication.publisher_run===52218579679&&X.publication.original_run===52214056762&&X.publication.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&X.publication.complete_member_count===387);
 ck("complete original canonical tree",X.whole.status==="PASS"&&X.whole.failures.length===0&&X.whole.additions.length===387);
 ck("no preparation proof actions or claim",f.compiler_invocations===0&&f.checker_invocations===0&&f.original_intake_main_invocations===0&&f.new_acceptance_claimed===false&&f.all_new_targets_uncompiled===true);
 ck("unchanged proof resource limits",p.limits.cpu_affinity_count===1&&p.limits.threads===1&&p.limits.address_space_bytes===8589934592&&p.limits.proof_action_cpu_seconds===1200&&p.limits.proof_action_wall_seconds===1210);
 return{schema:"p196.e8.leading716-actual-source-admission-checks.v1",status:"PASS_SOURCE_ONLY_READY_FOR_FIRST_NATIVE",check_count:checks.length,checks,accepted_dependency_count:101,local_source_remote_gets:0,opaque_body_reads:0,new_accepted_modules:0,new_accepted_endpoints:0};
})