function verifyCurrentAuthority(input){
const checks=[];function ck(check,p){checks.push({check,passed:!!p});if(!p)throw Error(check);}const eq=(a,b)=>canon(a)===canon(b);
const a=input.activation,d=input.disabled,c=input.enabled,r=input.review,t=input.target;
ck("activation exact genuine inactive sole parent",a.sha==="a8de250e3febf3b487a551bcf3ea462d2e8359ef"&&a.parents.length===1&&a.parents[0].sha==="08a78094bc8e1be27201575e6dea2bc501c09409");
const root="research/checkpoints/f86-tenth44-retry3-original-collector-design-20261225/";
ck("activation exactly three permitted changed files",a.files.length===3&&eq(a.files.map(f=>[f.filename,f.status]).sort(),[[root+"INPUTS.json","modified"],[root+"INDEPENDENT_CONTROL_REVIEW.json","modified"],[".github/workflows/research-f86-tenth44-retry3-original-data-20261225.yml","added"]].sort()));
ck("actual enabled-input Git identity is activated file",a.files.find(f=>f.filename===root+"INPUTS.json").sha===pins(input.enabled_text).git_blob_sha1);
ck("actual genuine-review Git identity is activated file",a.files.find(f=>f.filename===root+"INDEPENDENT_CONTROL_REVIEW.json").sha===pins(input.review_text).git_blob_sha1);
ck("actual workflow is unchanged approved file",a.files.find(f=>f.status==="added").sha===pins(input.workflow).git_blob_sha1);
ck("disabled remains historical and enabled current",d.enabled===false&&c.enabled===true);
const proj=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!["enabled","review"].includes(k)));
ck("finalization changes only enabled and review",eq(proj(d),proj(c)));
ck("exact two-field review descriptor",eq(Object.keys(c.review).sort(),["file","sha256"])&&c.review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&c.review.sha256===pins(input.review_text).sha256);
ck("genuine Root current collector approval",r.schema===1&&r.status==="PASS_TENTH44_R3_ORIGINAL_DATA_COLLECTOR_INACTIVE"&&r.reviewer==="root64 /root"&&r.candidate.commit==="08a78094bc8e1be27201575e6dea2bc501c09409"&&r.data_only_intake_approved===true&&r.native_proof_execution_approved===false);
ck("approved complete immutable map exact",eq(r.approved_immutable_input_sha256,c.immutable_files)&&Object.keys(c.immutable_files).length===165);
ck("approved serialized input projection exact",r.approved_input_projection_sha256===pins(canon(proj(c))).sha256);
ck("approved original identity exact",eq(r.approved_original,c.original)&&c.original.run_id===51925860684);
ck("approved source code exact",r.approved_code_sha256["collect_original.py"]===pins(input.code).sha256);
ck("actual original log has separate immutable saved identity",pins(input.log).git_blob_sha1==="559fc6c22b7d57c3a6fa23ca350f3c6f7d242e96");
for(const [path,body] of Object.entries(input.authority)){const row=input.inactive.files.find(f=>f.filename===root+path);ck("whole candidate authority "+path,!!row&&row.sha===pins(body).git_blob_sha1&&c.immutable_files[path]===pins(body).sha256);}
const prior=input.inactive.files;
for(const [path,body] of [["collect_original.py",input.code],["TARGET_BINDINGS.json",input.target_text]])ck("actual unchanged candidate body "+path,prior.find(f=>f.filename===root+path)?.sha===pins(body).git_blob_sha1&&c.immutable_files[path]===pins(body).sha256);
ck("current full source review genuine and exact source/audit",input.source_review.status==="PASS_UNCOMPILED"&&input.source_review.candidate.commit==="eea8b17d9b9557bd6cd4db8a5dac056f57695483"&&input.source_review.source.sha256===t.target.source_sha256&&input.source_review.audit.sha256===t.target.audit_sha256);
ck("current native controls approved exact44 scope",input.native_review.status==="PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(input.native_review.approved_scope,{accepted_inputs:44,new_modules:1,new_endpoints:1,native_stages:3}));
ck("collector original acquisition boundary exact",eq(c.acquisition,{artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false}));
ck("Root genuine approval independently checked3488",r.static_verification.independent_DATA_checks===3488&&r.static_verification.all_pass===true&&r.independence.reviewer_authored_current_collector===false);
return{status:"PASS_CURRENT_ACTIVATION_AND_GENUINE_AUTHORITY_BINDINGS",checks,check_count:checks.length,failed_checks:0,reviewer_prior_collector_authorship:true,no_independent_collector_control_reapproval:true};
}