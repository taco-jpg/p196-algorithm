(function verifySeamHeadsFreeze(X,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const {freeze:f,plan:p,commit:c,publication:pub}=X,s=p.seam_heads_left624_staging;
 const names=["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam","P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"],pins=["04b80472fd8a95540750b402ee73b41d583caea2","9ceeae862f59d13a8aea80efc489b30e59c794f4"];
 ck("exact LOCAL source",f.source_commit==="1e6e20ed104b27a5ab38200f06ca4b4589b4a1cb"&&f.source_tree==="966b392b1dd92735f8afd145b89680b4096ea609"&&c.source_commit===f.source_commit&&c.source_tree===f.source_tree);
 ck("uncompiled without remote mutation",c.status==="LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED"&&c.remote_ref_mutations===0&&!c.new_acceptance_claimed);
 const pp=G.textPin(X.planText);
 ck("exact emitted plan",pp.git_blob==="78735f34bd8a30cd8a70f4081abf4576d7a2abd9"&&pp.sha256===f.source_plan.sha256&&pp.bytes===f.source_plan.bytes&&f.source_input_plan_sha256===pp.sha256);
 ck("two ordered targets",eq(p.target_order,names)&&eq(Object.keys(p.modules),names));
 for(let i=0;i<2;i++){const name=names[i],t=p.modules[name],sp=G.textPin(X.sources[i]),prior=X.genuine.sources.find(r=>r.module===name);
  ck("exact reviewed source "+name,sp.git_blob===pins[i]&&eq(sp,prior.source));
  ck("exact three endpoints "+name,t.sha256===sp.sha256&&t.bytes===sp.bytes&&eq(t.endpoints,prior.endpoints.map(e=>e.name))&&t.endpoints.length===3);
  ck("exact import "+name,eq(t.imports,[i===0?"P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts":names[0]]));
  for(const e of prior.endpoints)ck("same public type "+e.name,X.sources[i].includes(e.type+" := by"));
  ck("source original leaf "+name,pub.files.some(r=>r.path.endsWith("/freeze/changed_files/"+t.path)&&r.git_blob_sha===sp.git_blob&&r.sha256===sp.sha256&&r.bytes===sp.bytes));
  ck("target not already accepted "+name,!Object.hasOwn(X.map,name));
  for(const a of t.imports.filter(a=>a.startsWith("P196.")))ck("accepted or earlier cohort "+a,!!X.map[a]||names.indexOf(a)>=0&&names.indexOf(a)<i);
 }
 ck("source genuine reused",X.genuine.status==="PASS_SOURCE_PAIR_READY_RUNTIME_INPUT_PENDING"&&!X.genuine.compiled&&X.genuine.failures===0&&X.genuine.proof_replay===0&&X.genuine.newly_accepted_endpoints===0);
 ck("exact LEFT624 map",Object.keys(X.map).length===624&&G.textPin(X.mapText).git_blob==="41f661881b9791e2e72a6c7957541d1d94966520");
 ck("exact actual input",eq(f.actual_input,p.native_input)&&f.actual_input.pairs===624&&f.actual_input.modules_sha256===G.textPin(X.mapText).sha256&&f.actual_input.intake_receipt_sha256==="8330e33f6063b75725a5765a25bcd5b833586bd418b91e93240c4ebed14af8a8"&&f.actual_input.source_plan_sha256==="eefbf9202c514eba621591e5fd97ccfdbabea65e3f3de630e79f2bbca398bc20");
 ck("required101 count",X.required.record_count===101&&Object.keys(X.required.records).length===101);
 for(const [n,r]of Object.entries(X.required.records))ck("exact accepted supplier "+n,eq(r,X.map[n]));
 const seen=new Set(),active=new Set();function visit(n){if(!n.startsWith("P196."))return;if(names.includes(n)){p.modules[n].imports.forEach(visit);return;}ck("accepted import exists "+n,!!X.map[n]);if(seen.has(n))return;ck("acyclic import "+n,!active.has(n));active.add(n);(X.map[n].imports||[]).forEach(visit);active.delete(n);seen.add(n);}
 names.forEach(n=>p.modules[n].imports.forEach(visit));
 ck("exact101 closure",seen.size===101&&eq([...seen].sort(),Object.keys(X.required.records).sort()));
 ck("stage100 original plus LEFT only",s.accepted_dependency_count===101&&s.original_dependency_count===100&&s.accepted_crop_count===0&&s.accepted_LEFT_count===1&&eq([...s.accepted_dependency_names].sort(),[...seen].sort()));
 ck("no pending external",s.pending_external_source_dependencies.length===0);
 ck("one ordered cohort edge",eq(s.same_cohort_imports,[{module:names[1],imports:[names[0]]}]));
 ck("changed manifest exact",G.textPin(X.changedText).sha256===f.changed_files_sha256);
 ck("zero proof validation",G.textPin(X.validationText).sha256===f.source_validation_sha256&&X.validation.builds===0&&X.validation.replays===0&&X.validation.axiom_audits===0);
 ck("actual stage exact",G.textPin(X.stagingText).sha256===f.staging_review_sha256&&X.staging.accepted_dependency_count===101&&X.staging.selected_target_count===2&&X.staging.selected_endpoint_count===6&&!X.staging.compiler_invoked&&!X.staging.checker_invoked&&!X.staging.new_acceptance_claimed);
 ck("opaque bundle metadata",X.bundle.git_blob_sha==="a45f7ed0fbf8d844424dda6be572e74962c5253f"&&X.bundle.bytes===5544730&&X.bundle.sha256===f.bundle.sha256&&X.bundle.bytes===f.bundle.bytes);
 ck("successful actual upload",X.upload.ACTUAL_ARTIFACT_ID==="18020810477"&&X.upload.ACTUAL_ARTIFACT_DIGEST==="06c0fa174a3a5d74b7f3862cd4c5de0207689c2393afa6398c795ab3aac36d3c"&&X.upload.ARCHIVE_OUTCOME==="success"&&X.upload.FREEZE_OUTCOME==="success"&&X.upload.proof_actions===0);
 ck("inherited producer status qualified",X.upload.status==="POSTSEVEN_LATE_SOURCE_PREPARATION_AND_PRESERVATION_PASS"&&f.status==="SEAM_HEADS_LEFT624_FROZEN_NOT_COMPILED");
 ck("exact first collector",pub.publisher_commit==="2184ba7f8bdfcd5f70b9399ebeb022742b1c6e4f"&&pub.publisher_run===52225017312&&pub.original_run===52219184774&&pub.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&pub.complete_member_count===380);
 ck("380 complete canonical original files",X.whole.status==="PASS"&&X.whole.failures.length===0&&X.whole.additions.length===380);
 ck("uncompiled two modules six endpoints",f.compiler_invocations===0&&f.checker_invocations===0&&f.original_intake_main_invocations===0&&!f.new_acceptance_claimed&&f.all_new_targets_uncompiled&&f.proof_modules===2&&f.printed_endpoints===6);
 ck("unchanged limits",p.limits.cpu_affinity_count===1&&p.limits.threads===1&&p.limits.address_space_bytes===8589934592&&p.limits.proof_action_cpu_seconds===1200&&p.limits.proof_action_wall_seconds===1210);
 return{schema:"p196.e8.seam-heads-actual-source-checks.v1",status:"PASS_SOURCE_ONLY_READY_FOR_FIRST_NATIVE",checks,check_count:checks.length,accepted_dependency_count:101,new_accepted_modules:0,new_accepted_endpoints:0,local_source_remote_gets:0,opaque_body_reads:0};
})
