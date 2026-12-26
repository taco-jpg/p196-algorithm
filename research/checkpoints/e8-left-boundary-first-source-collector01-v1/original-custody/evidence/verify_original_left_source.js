function verifyLeftOriginalSource(){
 const key="LeftSourceCollector01",H=eval(load("RootRecoveryUtilitiesSource")),r=load(key+"Receipt"),p=load(key+"Packet"),b=load(key+"OriginalBodies"),bp=load(key+"OriginalBodyPins"),a=JSON.parse(b["freeze/ACTUAL_SOURCE_COMMIT.json"]),f=JSON.parse(b["freeze/FREEZE_RECEIPT.json"]),ch=JSON.parse(b["freeze/CHANGED_FILES.json"]),intent=JSON.parse(b["freeze/COMMIT_INTENT.json"]),checks=[],eq=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y));
 function ck(name,ok){checks.push({name,ok:!!ok});if(!ok)throw Error(name);}
 ck("Successful exact first collector",r.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&r.publisher_commit===load(key+"ExecutionCommit")&&r.publisher_run===52005356934&&r.files.length===388&&r.proof_calls===0&&r.intake_calls===0);
 ck("All388 original files and base exact",load(key+"WholeOutputVerification").checks.length===437);
 ck("Original producer exact",r.original_run===52001457584&&r.original_job===160782446477&&r.original_head==="a1aee50ed45c01857b6e347925c8e1bb0368b28e"&&r.original_attempt===1);
 for(const x of p.original.selected_originals){const y=r.artifacts.find(y=>y.artifact_id===x.id);ck("Original archive bytes "+x.id,!!y&&y.bytes===x.bytes&&y.sha256===x.sha256);}
 ck("Actual source commit/tree",a.source_commit===f.source_commit&&a.source_tree===f.source_tree&&intent.tree===a.source_tree&&a.parent_commit===f.parent_commit&&intent.parent===a.parent_commit&&a.source_commit==="7b2510496bc5d989fc9720e6ba1ae1a4e373f216");
 ck("Source-only1/2 freeze",f.status==="LEFT_BOUNDARY_FROZEN_NOT_COMPILED"&&f.all_new_targets_uncompiled&&f.all_preexisting_sources_preserved&&f.proof_modules===1&&f.printed_endpoints===2&&f.target_count===1&&f.required_project_dependencies===100);
 for(const name of["compiler_invocations","checker_invocations","original_intake_main_invocations","predicate_or_graph_queries","remote_ref_mutations"])ck("Zero original proof or ref action "+name,f[name]===0);
 ck("Reviewed original622 input",eq(f.actual_input,p.scope.accepted_input));
 ck("Full reviewed plan",f.source_plan.sha256===load(key+"ExpectedPlanPin").sha256&&f.source_plan.bytes===load(key+"ExpectedPlanPin").bytes&&f.source_input_plan_sha256===f.source_plan.sha256&&eq(f.source_plan,intent.source_plan));
 const prefix="reports/research/EightLeftBoundarySource01/52001457584/original_output/",planRow=r.files.find(x=>x.path===prefix+"freeze/left_boundary01_source_pins.json"),bundleRow=r.files.find(x=>x.path===prefix+"freeze/"+f.bundle.path),deltaRows=r.files.filter(x=>x.sha256===f.source_delta_sha256);
 ck("Rooted original plan",planRow?.git_blob_sha===load(key+"ExpectedPlanPin").git_blob&&planRow.sha256===f.source_plan.sha256&&planRow.bytes===f.source_plan.bytes);
 ck("Rooted original bundle",bundleRow?.sha256===f.bundle.sha256&&bundleRow.bytes===f.bundle.bytes&&f.bundle_base==="d788998ed6ac44d7ec5c3549ab48990e47ec417d");
 ck("Unique original delta",deltaRows.length===1);
 ck("Changed ledger bound",bp["freeze/CHANGED_FILES.json"].sha256===f.changed_files_sha256&&intent.changed_files_sha256===f.changed_files_sha256&&ch.base_commit===f.parent_commit&&ch.all_preexisting_sources_preserved&&ch.files.length===38);
 for(const x of ch.files){const y=r.files.find(y=>y.path===prefix+"freeze/changed_files/"+x.path);ck("Exact changed source "+x.path,!!y&&y.sha256===x.sha256&&y.bytes===x.bytes);}
 const sourceRows=r.files.filter(x=>x.path.endsWith("/EightBulkLeftBoundaryPrefixObstruction.lean"));ck("Two exact original proof-source copies",sourceRows.length===2&&sourceRows.every(x=>x.git_blob_sha==="c8a77a455d0e3d29147ddcda3ef19eee293c7370"&&x.bytes===8013&&x.sha256===p.scope.targets[0].sha256));
 ck("No new mathematical claim",f.new_acceptance_claimed===false&&a.new_acceptance_claimed===false);
 const sv=r.files.find(x=>x.path===prefix+"evidence/SOURCE_VALIDATION.json");ck("Original zero-proof maintenance digest",sv?.sha256===f.source_validation_sha256&&intent.source_validation.status==="SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE"&&intent.source_validation.builds===0&&intent.source_validation.replays===0);
 const pin=x=>({git_blob:x.git_blob_sha,sha256:x.sha256,bytes:x.bytes});
 return{schema:"e8-root-left-boundary-original-source-custody-binding-v1",status:"EXACT_ORIGINAL_LEFT_SOURCE_FREEZE_CLOSED_UNCOMPILED",checks,actual_source_commit:a.source_commit,actual_source_tree:a.source_tree,parent:a.parent_commit,plan:{...pin(planRow),source_path:f.source_plan.path,original_path:planRow.path},bundle:{...pin(bundleRow),original_path:bundleRow.path,base:f.bundle_base},delta:pin(deltaRows[0]),changed_files:38,original_files:388,whole_output_checks:437,source:p.scope.targets[0],scope:{modules:1,endpoints:2,full_original622_records:100},new_mathematical_acceptance:0};
}
