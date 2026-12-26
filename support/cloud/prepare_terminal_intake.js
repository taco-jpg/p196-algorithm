return function prepareTerminalIntake({run,job,artifact,nowUtc,authorityReference,priorEvidence}) {
  const require=(x,m)=>{if(!x)throw Error(m);};
  require(run.id===51950175185 && run.run_attempt===1 && run.head_sha==="d8f4c5d07481a99a4c69794fab1747b5ae71578c" && run.head_branch==="maintenance/subject-migration-final-current244-20261225","Exact original producer identity required");
  require(run.status==="completed" && ["success","failure"].includes(run.conclusion),"Original run must be terminal success or failure");
  require(run.repository?.id===1417407400 && run.repository?.full_name==="taco-jpg/p196-algorithm","Original repository identity required");
  require(job.id===160620100631 && job.run_id===run.id && job.name==="native" && job.head_sha===run.head_sha && job.status==="completed" && ["success","failure"].includes(job.conclusion),"Exact completed native job required");
  require(artifact.expired===false && artifact.workflow_run?.id===run.id && artifact.workflow_run?.head_sha===run.head_sha && artifact.workflow_run?.head_branch===run.head_branch && artifact.workflow_run?.repository_id===1417407400 && artifact.workflow_run?.head_repository_id===1417407400,"Exact original artifact producer required");
  require(Number.isSafeInteger(artifact.id)&&artifact.id>0 && Number.isSafeInteger(artifact.size_in_bytes)&&artifact.size_in_bytes>0 && artifact.size_in_bytes<=8388608,"Original artifact bound");
  require(/^sha256:[0-9a-f]{64}$/.test(artifact.digest),"Actual provider digest required");
  require(/^[A-Za-z0-9][A-Za-z0-9._-]{0,199}$/.test(artifact.name),"Exact artifact name required");
  require(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/.test(artifact.created_at)&&/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/.test(artifact.expires_at),"Actual original creation and expiry required");
  const now=Date.parse(nowUtc),expiry=Date.parse(artifact.expires_at);
  require(Number.isFinite(now)&&Number.isFinite(expiry),"Actual clock required");
  const days=Math.min(30,Math.floor((expiry-now-87600000)/86400000));
  require(days>=1 && now+days*86400000+87600000<=expiry,"Same-access backup cannot outlive original retention");
  require(typeof authorityReference==="string" && authorityReference.length>0 && authorityReference.length<=512 && /^[\x20-\x7e]+$/.test(authorityReference),"Actual Root authority reference required");
  require(Array.isArray(priorEvidence)&&priorEvidence.length>0&&priorEvidence.length<=4,"One to four genuine prior evidence descriptors required");
  const records=load("root301CollectorCustodySuccessorRecords");
  const request=JSON.parse(records["templates/request.template.json"].body);
  for(const expected of request.input.expected_steps) {
    const matches=job.steps.filter(s=>s.name===expected.name);
    require(matches.length===1&&matches[0].status==="completed"&&["success","failure","skipped","cancelled","timed_out"].includes(matches[0].conclusion),"Exact terminal named step required: "+expected.name);
    expected.conclusion=matches[0].conclusion;
  }
  request.branch="maintenance/subject-migration-evidence-custody-"+run.id+"-"+artifact.id;
  request.input.run_conclusion=run.conclusion; request.input.job_conclusion=job.conclusion;
  request.input.artifact={id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7),created_at:artifact.created_at};
  request.input.prior_evidence=priorEvidence;
  const cap=JSON.parse(records["templates/opaque-original-backup.template.json"].body);
  Object.assign(cap,{enabled:true,original_artifact_id:artifact.id,original_artifact_bytes:artifact.size_in_bytes,original_artifact_sha256:artifact.digest.slice(7),destination_artifact:"p196-opaque-original-"+run.id+"-"+artifact.id,original_expires_at:artifact.expires_at,retention_days:days,root_authorization_reference:authorityReference});
  request.input.opaque_original_backup=cap;
  request.authorization.original_zip_prior_acquisitions=0;
  request.authorization.reference=authorityReference;
  require(request.authorization.current_executor==="301"&&request.authorization.current_fence===16,"Current transport ownership must be verified separately");
  const inputBody=C(request.input);
  return {status:"EXACT_TERMINAL_INPUT_PREPARED_NOT_APPROVED_NOT_ACTIVATED",request,input:{body:inputBody,pin:H.pin(inputBody)},provider_binding:{run_id:run.id,job_id:job.id,artifact_id:artifact.id,run_conclusion:run.conclusion,job_conclusion:job.conclusion,steps:request.input.expected_steps.length,original_expires_at:artifact.expires_at,backup_retention_days:days},root_review:null,activation:null};
};