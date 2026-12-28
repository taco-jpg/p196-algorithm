(function verifyLeading312Freeze(X,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const {freeze:f,plan:p,commit:c,publication:pub}=X,s=p.leading_three_twelve_prefix624_staging;
 const name="P196.NeutralNineCap.EightBulkThreeTwelvePrefixExclusion",endpoint="NeutralNineCap.EightBulkThreeTwelvePrefixExclusion.returning_phase_eight_three_or_twelve_eighteen_pair_impossible",t=p.modules[name],sp=G.textPin(X.source);
 ck("exact LOCAL source",f.source_commit==="e258ffbada7f6082ef3ddf02a212168e1dec0c3e"&&f.source_tree==="efbe7bca0c743a596e62c64640eea883fd56d710"&&c.source_commit===f.source_commit&&c.source_tree===f.source_tree);
 ck("uncompiled without remote mutation",c.status==="LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED"&&c.remote_ref_mutations===0&&!c.new_acceptance_claimed);
 const planPin=G.textPin(X.planText);
 ck("exact emitted plan",planPin.git_blob==="cae4a9475b837cae4c67c993633ebcf0b032f435"&&planPin.sha256===f.source_plan.sha256&&planPin.bytes===f.source_plan.bytes&&f.source_input_plan_sha256===planPin.sha256);
 ck("one exact ordered target",eq(p.target_order,[name])&&eq(Object.keys(p.modules),[name]));
 ck("exact already-reviewed source",sp.git_blob==="2a5678fe679b7779f14f6f52c7ded853c2379518"&&eq(sp,X.genuine.source));
 ck("unchanged import and public endpoint",t.sha256===sp.sha256&&t.bytes===sp.bytes&&eq(t.imports,["P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion"])&&eq(t.endpoints,[endpoint]));
 ck("public type from complete genuine",X.genuine.public_types.length===1&&X.genuine.public_types[0].name===endpoint&&X.source.includes(X.genuine.public_types[0].header+" := by"));
 ck("source original leaf",pub.files.some(r=>r.path.endsWith("/freeze/changed_files/"+t.path)&&r.git_blob_sha===sp.git_blob&&r.sha256===sp.sha256&&r.bytes===sp.bytes));
 ck("genuine reused without repeated proof",X.genuine.status==="PASS_GENUINE_SOURCE_API_AND_CUSTODY_UNCOMPILED"&&!X.genuine.compiled&&X.genuine.new_accepted_modules===0&&X.genuine.proof_rebuilds===0&&X.genuine.proof_replays===0);
 ck("new target not accepted",!Object.hasOwn(X.map,name));
 ck("exact Prefix624 map",Object.keys(X.map).length===624&&G.textPin(X.mapText).git_blob==="1fd7602962ee33a50003608b10d96656032b27df");
 ck("exact accepted input triple",eq(f.actual_input,p.native_input)&&f.actual_input.pairs===624&&f.actual_input.modules_sha256===G.textPin(X.mapText).sha256&&f.actual_input.intake_receipt_sha256==="38a4e5a87d65235a3c4689b3be72436b6a8193f6bfc5c2078d61ec78c7df98f6"&&f.actual_input.source_plan_sha256==="0241d2c5f9e7ca53de1404dee81881a828375da3e01f373f12e85fa1bd58a866");
 ck("required102 count",X.required.count===102&&Object.keys(X.required.records).length===102);
 for(const [n,r]of Object.entries(X.required.records))ck("exact accepted supplier "+n,eq(r,X.map[n]));
 const seen=new Set(),active=new Set();function visit(n){if(!n.startsWith("P196."))return;ck("accepted import exists "+n,!!X.map[n]);if(seen.has(n))return;ck("acyclic import "+n,!active.has(n));active.add(n);(X.map[n].imports||[]).forEach(visit);active.delete(n);seen.add(n);}
 t.imports.forEach(visit);
 ck("exact102 closure",seen.size===102&&eq([...seen].sort(),Object.keys(X.required.records).sort()));
 ck("stage100 original plus Crop plus Prefix",s.accepted_dependency_count===102&&s.original_dependency_count===100&&s.accepted_crop_count===1&&s.accepted_prefix_count===1&&eq([...s.accepted_dependency_names].sort(),[...seen].sort()));
 ck("no pending external or cohort",s.pending_external_source_dependencies.length===0&&s.same_cohort_imports.length===0);
 ck("changed manifest exact",G.textPin(X.changedText).sha256===f.changed_files_sha256);
 ck("zero proof validation",G.textPin(X.validationText).sha256===f.source_validation_sha256&&X.validation.builds===0&&X.validation.replays===0&&X.validation.axiom_audits===0);
 ck("actual stage exact",G.textPin(X.stagingText).sha256===f.staging_review_sha256&&X.staging.accepted_dependency_count===102&&X.staging.selected_target_count===1&&X.staging.selected_endpoint_count===1&&!X.staging.compiler_invoked&&!X.staging.checker_invoked&&!X.staging.new_acceptance_claimed);
 ck("opaque bundle exact metadata",X.bundle.git_blob_sha==="ddab8e9025dd3d3f88d0cc89ab6f7df35f8c508b"&&X.bundle.bytes===5441872&&X.bundle.sha256===f.bundle.sha256&&X.bundle.bytes===f.bundle.bytes);
 ck("actual successful upload",X.upload.ACTUAL_ARTIFACT_ID==="18019648098"&&X.upload.ACTUAL_ARTIFACT_DIGEST==="76a0adfc5113262e2bfe8fe5b539e71d8640e4b4ac43ccc2c39330be0e8e5f6e"&&X.upload.ARCHIVE_OUTCOME==="success"&&X.upload.FREEZE_OUTCOME==="success"&&X.upload.proof_actions===0);
 ck("exact first collector",pub.publisher_commit==="ca5fa5a18f965c1967463189c38c83541aadbed9"&&pub.publisher_run===52224298918&&pub.original_run===52219175701&&pub.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&pub.complete_member_count===376);
 ck("376 complete canonical original files",X.whole.status==="PASS"&&X.whole.failures.length===0&&X.whole.additions.length===376);
 ck("uncompiled one module one endpoint",f.compiler_invocations===0&&f.checker_invocations===0&&f.original_intake_main_invocations===0&&!f.new_acceptance_claimed&&f.all_new_targets_uncompiled&&f.proof_modules===1&&f.printed_endpoints===1);
 ck("unchanged limits",p.limits.cpu_affinity_count===1&&p.limits.threads===1&&p.limits.address_space_bytes===8589934592&&p.limits.proof_action_cpu_seconds===1200&&p.limits.proof_action_wall_seconds===1210);
 return{schema:"p196.e8.leading312-actual-source-checks.v1",status:"PASS_SOURCE_ONLY_READY_FOR_FIRST_NATIVE",checks,check_count:checks.length,accepted_dependency_count:102,new_accepted_modules:0,new_accepted_endpoints:0,local_source_remote_gets:0,opaque_body_reads:0};
})
