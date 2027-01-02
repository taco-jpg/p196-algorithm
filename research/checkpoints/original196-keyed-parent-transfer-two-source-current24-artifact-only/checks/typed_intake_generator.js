function createTypedIntake(I,H){
 const M=JSON.parse(I.manifest),frozen=JSON.parse(I.manifest);
 frozen.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 frozen.review_evidence.current_distinct_control_review={status:"SYNTHETIC_FIXTURE_ONLY_NOT_ROOT_APPROVAL"};
 frozen.review_evidence.Root_freeze_review={status:"SYNTHETIC_FIXTURE_ONLY_NOT_ROOT_APPROVAL"};
 const mt=JSON.stringify(frozen,null,2)+"\n",run={id:90000000001,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",head_sha:"a".repeat(40),repository:{full_name:M.repository},path:M.workflow_path,workflow_id:900000001};
 const job={id:90000000002,run_id:run.id,status:"in_progress",name:M.workflow_job_name,head_sha:run.head_sha};
 const stem=M.prefix.split("/").pop();
 return{prepared_manifest:M,manifest:frozen,manifest_utf8:mt,manifest_identity:H(mt),catalog:JSON.parse(I.catalog),catalog_utf8:I.catalog,providers:JSON.parse(I.providers),provider_catalog_utf8:I.providers,run,jobs:{total_count:1,jobs:[job]},probe:{id:90000000003,expired:false,workflow_run:{id:run.id,head_sha:run.head_sha},name:stem+"-"+run.id+"-audit-probe"},context:{id:90000000004,expired:false,workflow_run:{id:run.id,head_sha:run.head_sha},name:stem+"-"+run.id+"-initial-context-metadata"}};
}
