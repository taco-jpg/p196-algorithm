(function verifyPostLateFreeze(X,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const {freeze:f,plan:p,commit:c,publication:pub}=X,s=p.postseven_late_foundation624_staging;
 const names=["P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions","P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"],pins=["b18db9fe7a60d84ec401377757ac5625a4758b99","983f1c5b55cd6fc4ba1a695eba1711f5db886d92"];
 ck("exact LOCAL source",f.source_commit==="0f9840ce87a5d852dc0b95bd17e9a3e958f1a17b"&&f.source_tree==="2d1923a6a5e19c9011b234eda6c72c2903ab2498"&&c.source_commit===f.source_commit&&c.source_tree===f.source_tree);
 ck("uncompiled without remote mutation",c.status==="LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED"&&c.remote_ref_mutations===0&&!c.new_acceptance_claimed);
 const planPin=G.textPin(X.planText);
 ck("exact actual plan",planPin.sha256===f.source_plan.sha256&&planPin.bytes===f.source_plan.bytes&&f.source_input_plan_sha256===planPin.sha256);
 ck("two ordered targets",eq(p.target_order,names)&&eq(Object.keys(p.modules),names));
 for(let i=0;i<2;i++){const name=names[i],t=p.modules[name],sp=G.textPin(X.sources[i]),prior=X.genuine.sources.find(r=>r.module===name);
  ck("exact reviewed source "+name,sp.git_blob===pins[i]&&eq(sp,prior.source));
  ck("same imports and two public endpoints "+name,t.sha256===sp.sha256&&t.bytes===sp.bytes&&eq(t.imports,prior.imports)&&eq(t.endpoints,prior.endpoints)&&t.endpoints.length===2);
  ck("source original leaf "+name,pub.files.some(r=>r.path.endsWith("/freeze/changed_files/"+t.path)&&r.git_blob_sha===sp.git_blob&&r.sha256===sp.sha256&&r.bytes===sp.bytes));
  ck("target not already accepted "+name,!Object.hasOwn(X.map,name));
  for(const a of t.imports.filter(a=>a.startsWith("P196.")))ck("accepted or earlier cohort "+a,!!X.map[a]||names.indexOf(a)>=0&&names.indexOf(a)<i);
 }
 ck("source genuine reused without proof execution",X.genuine.compiler_calls===0&&X.genuine.kernel_replays===0&&X.genuine.failed===0);
 ck("exact Foundation624 map",Object.keys(X.map).length===624&&G.textPin(X.mapText).git_blob==="3cc46da283f1806ef380d1b7051f1c139d3e2cbf");
 ck("exact actual input",eq(f.actual_input,p.native_input)&&f.actual_input.pairs===624&&f.actual_input.modules_sha256===G.textPin(X.mapText).sha256&&f.actual_input.intake_receipt_sha256==="a191ac22c646b342430d094b76b4d9773df6aa40a8d20a80ccae1c125f72961c"&&f.actual_input.source_plan_sha256==="5fc092069eae290a6b003a9ee0cf5f88688d00bf8d603792c316031ca66988af");
 ck("required102 count",X.required.record_count===102&&Object.keys(X.required.records).length===102);
 for(const [n,r]of Object.entries(X.required.records))ck("exact accepted supplier "+n,eq(r,X.map[n]));
 const seen=new Set(),active=new Set();function visit(n){if(!n.startsWith("P196."))return;if(names.includes(n)){p.modules[n].imports.forEach(visit);return;}ck("accepted import exists "+n,!!X.map[n]);if(seen.has(n))return;ck("acyclic import "+n,!active.has(n));active.add(n);(X.map[n].imports||[]).forEach(visit);active.delete(n);seen.add(n);}
 names.forEach(n=>p.modules[n].imports.forEach(visit));
 ck("exact102 closure",seen.size===102&&eq([...seen].sort(),Object.keys(X.required.records).sort()));
 ck("stage uses100 original plus Crop plus Foundation",s.accepted_dependency_count===102&&s.original_dependency_count===100&&s.accepted_crop_count===1&&s.accepted_foundation_count===1&&eq([...s.accepted_dependency_names].sort(),[...seen].sort()));
 ck("no pending external dependency",s.pending_external_source_dependencies.length===0);
 ck("exact one cohort edge",eq(s.same_cohort_imports,[{module:names[1],imports:[names[0]]}]));
 ck("changed manifest exact",G.textPin(X.changedText).sha256===f.changed_files_sha256);
 ck("zero proof validation exact",G.textPin(X.validationText).sha256===f.source_validation_sha256&&X.validation.builds===0&&X.validation.replays===0&&X.validation.axiom_audits===0);
 ck("actual stage exact",G.textPin(X.stagingText).sha256===f.staging_review_sha256&&X.staging.accepted_dependency_count===102&&X.staging.selected_target_count===2&&X.staging.selected_endpoint_count===4&&!X.staging.compiler_invoked&&!X.staging.checker_invoked&&!X.staging.new_acceptance_claimed);
 ck("opaque bundle metadata",X.bundle.git_blob_sha==="5593a3c3d43c06fb8834a5e5fa0a333d6445a724"&&X.bundle.bytes===5472027&&X.bundle.sha256===f.bundle.sha256&&X.bundle.bytes===f.bundle.bytes);
 ck("successful actual upload",X.upload.ACTUAL_ARTIFACT_ID==="18017054548"&&X.upload.ACTUAL_ARTIFACT_DIGEST==="504253a657e7229dd2393f82e3aa9917e05a5ddbed605cc73fc646c0e84ae99f"&&X.upload.ARCHIVE_OUTCOME==="success"&&X.upload.FREEZE_OUTCOME==="success");
 ck("exact collector",pub.publisher_commit==="4467d88cf4efe1c85776157590761aedb63c161b"&&pub.publisher_run===52220034973&&pub.original_run===52215450700&&pub.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&pub.complete_member_count===384);
 ck("384 canonical original files",X.whole.status==="PASS"&&X.whole.failures.length===0&&X.whole.additions.length===384);
 ck("uncompiled two modules four endpoints",f.compiler_invocations===0&&f.checker_invocations===0&&f.original_intake_main_invocations===0&&!f.new_acceptance_claimed&&f.all_new_targets_uncompiled&&f.proof_modules===2&&f.printed_endpoints===4);
 ck("unchanged limits",p.limits.cpu_affinity_count===1&&p.limits.threads===1&&p.limits.address_space_bytes===8589934592&&p.limits.proof_action_cpu_seconds===1200&&p.limits.proof_action_wall_seconds===1210);
 return{schema:"p196.e8.postlate02-actual-source-checks.v1",status:"PASS_SOURCE_ONLY_READY_FOR_FIRST_NATIVE",checks,check_count:checks.length,accepted_dependency_count:102,new_accepted_modules:0,new_accepted_endpoints:0,local_source_remote_gets:0,opaque_body_reads:0};
})