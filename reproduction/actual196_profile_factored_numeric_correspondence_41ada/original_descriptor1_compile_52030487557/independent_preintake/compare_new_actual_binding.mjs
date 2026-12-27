import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

const base=path.dirname(new URL(import.meta.url).pathname);
const previous='/workspace/scratch/41adaf5a294f/factored_repair3_descriptor_independent';
const output=path.join(base,'comparison_results.json');
if(fs.existsSync(output))throw new Error('This new actual-binding comparison was already recorded; do not replay.');
const json=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const rawPin=raw=>({bytes:raw.length,sha256:crypto.createHash('sha256').update(raw).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from(`blob ${raw.length}\0`),raw])).digest('hex')});
const canonical=v=>JSON.stringify(v && typeof v==='object' ? (Array.isArray(v)?v.map(v=>JSON.parse(canonical(v))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canonical(v[k]))]))) : v);
const checks=[];
const eq=(id,actual,expected)=>checks.push({id,pass:canonical(actual)===canonical(expected),actual,expected});
const referenceFiles={
  'accepted_operations_review.json':'operations_review.json',
  'accepted_decoder_review.json':'decoder_binding_review.json',
  'accepted_operations_request.json':'input/current_ops_request.json',
  'accepted_intake_contract.json':'input/current_decoder_intake.json'
};
fs.mkdirSync(path.join(base,'reference'),{recursive:true});
const refs={};
for(const [name,oldPath] of Object.entries(referenceFiles)){
 const raw=fs.readFileSync(path.join(previous,oldPath));
 fs.writeFileSync(path.join(base,'reference',name),raw,{flag:'wx'});
 refs[name]={...rawPin(raw),source_relative_path:oldPath};
}
const g=json(path.join(base,'input/original_intake_guard.json'));
const c=json(path.join(base,'input/source_commit.json'));
const r=json(path.join(base,'input/terminal_run.json'));
const j=json(path.join(base,'input/terminal_attempt_jobs.json'));
const l=json(path.join(base,'input/source_run_listing.json'));
const d=json(path.join(base,'input/dispatch.json'));
const a=json(path.join(base,'input/root_source_adoption.json'));
const q=json(path.join(base,'reference/accepted_operations_request.json'));
const op=json(path.join(base,'reference/accepted_operations_review.json'));
const de=json(path.join(base,'reference/accepted_decoder_review.json'));
const intake=json(path.join(base,'reference/accepted_intake_contract.json'));
const retrieval=json(path.join(base,'input_retrieval.json'));
const expected={
 repository:'taco-jpg/p196-algorithm',
 publication_commit:'353809feb61cc8117d33bccd5f18e2386d4ef47c',
 publication_tree:'1a973eff261f50ef7ce437ebea42999f819c7258',
 source_commit:'1ae66725aaf4abe99a2eaa3dbf43be895517bd76',
 source_tree:'b6c44d9babe1328cda49017004297ab51f7e32a6',
 operations_commit:'2ce0308d6040d098b705b6ec47593f8d22c6237f',
 decoder_source_commit:'10262f80d00f28f6fd716fc690b052cd01bd592d',
 source_adoption_commit:'0a1bbe68820010c540f2beaca771a2b0a93fc695',
 independent_review_commit:'ab07e27f7e892cd4c40e1af1f10b038adf88aab1',
 run_id:52030487557,job_id:160875497648,run_attempt:1,event:'push',
 branch:'research/41ada-profile-factored-numeric-correspondence-lookup-key-meaning-repair3-descriptor1-compile',
 workflow:'.github/workflows/research-41ada-profile-factored-numeric-correspondence-lookup-key-meaning-repair3-descriptor1-compile.yml',
 workspace:'/home/runner/work/p196-algorithm/p196-algorithm'
};
for(const row of retrieval.records){
 const p=rawPin(fs.readFileSync(path.join(base,row.path)));
 for(const k of ['bytes','sha256','git_blob'])eq(`input.${row.path}.${k}`,p[k],row[k]);
 eq(`input.${row.path}.repository_path_git`,p.git_blob,row.returned_git_blob);
 eq(`input.${row.path}.immutable_commit`,row.source_commit,expected.publication_commit);
}
eq('guard.exact_known_identity',rawPin(fs.readFileSync(path.join(base,'input/original_intake_guard.json'))),{bytes:2039,sha256:'66a20b1a21ce3b0877fc11e5ff42f50aa7438245d53af9232b76f48a016e721d',git_blob:'18bd7e477b29cce7fa2d7913cfda7090f947a65c'});
eq('accepted.operations.review.identity',refs['accepted_operations_review.json'].git_blob,'81bb3fe31492a1a93231237a6a0cece902816529');
eq('accepted.decoder.review.identity',refs['accepted_decoder_review.json'].git_blob,'38c3b7096b9f0a5e2ea73c75f57070179e11d1c7');
eq('accepted.request.identity',refs['accepted_operations_request.json'].git_blob,'058eeec508e5b1001c243f7e7cdccb4fe4d554e2');
eq('accepted.intake_contract.identity',refs['accepted_intake_contract.json'].git_blob,'e474a4a58c23ab905de6dcebe98146bee5b9ecb9');
for(const k of ['source_commit','source_tree','operations_commit','decoder_source_commit','source_adoption_commit','run_id','job_id','run_attempt','event','branch','workflow'])eq('guard.'+k,g[k],expected[k]);
eq('candidate.sha',c.sha,expected.source_commit);
eq('candidate.tree',c.tree.sha,expected.source_tree);
eq('candidate.single_parent',c.parents.map(v=>v.sha),[expected.operations_commit]);
for(const [field,value] of Object.entries({id:expected.run_id,head_sha:expected.source_commit,head_branch:expected.branch,path:expected.workflow,event:'push',status:'completed',conclusion:'failure',run_attempt:1}))eq('terminal_run.'+field,r[field],value);
eq('terminal_run.repository',r.repository.full_name,expected.repository);
eq('terminal_run.head_repository',r.head_repository.full_name,expected.repository);
eq('terminal_run.repository_id_match',r.repository.id,r.head_repository.id);
eq('terminal_run.head_commit',r.head_commit.id,expected.source_commit);
eq('terminal_run.head_tree',r.head_commit.tree_id,expected.source_tree);
eq('attempt_jobs.total',j.total_count,1);
eq('attempt_jobs.array_length',j.jobs.length,1);
const job=j.jobs[0];
for(const [field,value] of Object.entries({id:expected.job_id,run_id:expected.run_id,head_sha:expected.source_commit,head_branch:expected.branch,run_attempt:1,status:'completed',conclusion:'failure'}))eq('terminal_job.'+field,job[field],value);
eq('source_run_listing.total',l.total_count,1);
eq('source_run_listing.array_length',l.workflow_runs.length,1);
for(const k of ['id','head_sha','head_branch','path','event','status','conclusion','run_attempt','workflow_id'])eq('source_run_listing.'+k,l.workflow_runs[0][k],r[k]);
for(const k of ['run_status','job_status'])eq('guard.'+k,g[k],'completed');
for(const k of ['run_conclusion','job_conclusion'])eq('guard.'+k,g[k],'failure');
eq('guard.one_source_run',g.exact_current_source_runs,l.total_count);
eq('guard.one_attempt_job',g.exact_attempt_jobs,j.total_count);
eq('dispatch.mode',d.mode,'FIRST_NEW_TARGET_COMPILE_ONLY');
eq('dispatch.parent',d.expected_parent,expected.operations_commit);
eq('dispatch.accepted_review',d.independent_review_sha256,refs['accepted_operations_review.json'].sha256);
eq('dispatch.exact_named_digest_set',Object.keys(d).filter(k=>k.endsWith('_sha256')&&k!=='independent_review_sha256').sort(),q.actual_named_dispatch_digest_fields.slice().sort());
for(const name of q.actual_named_dispatch_digest_fields)eq('dispatch.'+name,d[name],q.actual_named_dispatch_digests[name]);
eq('adoption.status',a.status,'PASS_ROOT_CURRENT_OPERATIONS_AND_DECODER_SOURCE_ADOPTION');
eq('adoption.operations',a.operations_commit,expected.operations_commit);
eq('adoption.decoder',a.decoder_source_commit,expected.decoder_source_commit);
eq('adoption.independent_review',a.independent_review_commit,expected.independent_review_commit);
eq('adoption.independent_review_tree',a.independent_review_tree,'6b4a4409a34c1387998fbabf63340fd56ab9ab2a');
for(const [name,desc] of [['operations',a.operations_peer],['decoder',a.decoder_peer]]){
 const rp=refs[name==='operations'?'accepted_operations_review.json':'accepted_decoder_review.json'];
 for(const k of ['bytes','sha256','git_blob'])eq(`adoption.${name}_peer.${k}`,desc[k],rp[k]);
}
eq('adoption.all_current_checks_pass',a.all_current_checks_pass,true);
for(const k of ['original_log_requests','decoder_invocations','archive_requests'])eq('guard.pre_intake_counter.'+k,g[k],0);
for(const k of ['workspace_observed','whole_original_log_sha256','whole_original_log_bytes','actual_new_compiler_outcome'])eq('guard.unobserved.'+k,g[k],null);
eq('guard.expected_workspace',g.workspace_expected,expected.workspace);
eq('guard.Root_ownership',g.Root_owns_original_and_decoder,true);
eq('guard.whole_hash_before_parsing',g.whole_hash_required_before_parsing,true);
for(const [k,v] of Object.entries({bytes:op.decoder_bytes,sha256:op.decoder_sha256,git_blob:op.decoder_git_blob,function:op.decoder_function,roles:op.fixed_roles}))eq('guard.decoder.'+k,g.decoder[k],v);
eq('guard.prior_closed',g.prior_original_closed,true);
eq('guard.prior_run',g.prior_run_id,op.actual_failed_run_id);
eq('guard.prior_job',g.prior_job_id,op.actual_failed_job_id);
eq('guard.prior_original_counts',g.prior_original_counts,{original:1,decoder:1,failure_verifier:1});
eq('guard.prior_verification',g.prior_failure_verification,a.verified_prior_failure.commit);
eq('adoption.prior_verification',a.verified_prior_failure.commit,'b721c44d4d46e693cc68826f99032099af5b4009');
eq('adoption.prior_status',a.verified_prior_failure.status,'VERIFIED_PRE_COMPILER_SOURCE_PREFLIGHT_FAILURE_NO_TARGET_OBJECT');
eq('adoption.prior_exception_stays_absent',a.verified_prior_failure.source_exception_message_available,false);
eq('guard.P196',g.P196,'UNRESOLVED');

const result={schema:'p196.factored.descriptor1.new_actual_preintake_comparisons.v1',scope:'New immutable actual tuple, dispatch consumption, and zero-intake ledger only. No accepted source, proof, decoder, or validator replay.',checks:checks.length,passed:checks.filter(v=>v.pass).length,failed:checks.filter(v=>!v.pass).length,records:checks};
fs.writeFileSync(output,JSON.stringify(result,null,2)+'\n',{flag:'wx'});
if(result.failed)throw new Error('New actual-binding comparison failure is retained; correct only failed assumptions.');
const review={
 schema:'p196.factored.descriptor1.independent_actual_preintake_review.v1',
 status:'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR3_DESCRIPTOR1_ACTUAL_PREINTAKE_BINDING',
 review_scope:'Actual provider tuple and untouched original-intake boundary only; provider failure is not classified as a compiler failure.',
 ...expected,
 provider_run_status:r.status,provider_run_conclusion:r.conclusion,provider_job_status:job.status,provider_job_conclusion:job.conclusion,
 exact_current_source_runs:1,exact_attempt_jobs:1,actual_compiler_outcome:null,actual_compile_receipt:null,actual_object:null,
 original_log_requests:0,decoder_invocations:0,archive_requests:0,whole_original_log_sha256:null,whole_original_log_bytes:null,workspace_observed:null,
 mathematical_source:{commit:op.source_commit,git_blob:op.source_git_blob,sha256:op.source_sha256,bytes:op.source_bytes},
 adopted_source_scope:{module:op.module,accepted_imports:op.accepted_dependencies,complete_closure:op.target_closure,prepared_inputs:op.protected_paths,prospective_compile_protections:op.prospective_compile_protection_entries,ordered_endpoints:op.ordered_endpoints},
 adopted_decoder:{source_commit:expected.decoder_source_commit,git_blob:op.decoder_git_blob,sha256:op.decoder_sha256,bytes:op.decoder_bytes,function:op.decoder_function,roles:op.fixed_roles,maximum_file_bytes:op.maximum_file_bytes,maximum_total_bytes:op.maximum_total_bytes,chunk_bytes:op.chunk_bytes,maximum_input_utf8_bytes:op.maximum_input_utf8_bytes},
 adopted_limits:{timeout_seconds:op.first_timeout_seconds,address_space_limit_bytes:op.address_space_limit_bytes,lean_threads:op.lean_threads,stack_kib:op.stack_kib,warning_as_error:op.warning_as_error},
 prior_original:{run_id:g.prior_run_id,job_id:g.prior_job_id,closed:true,original_log_requests:1,decoder_invocations:1,failure_verifier_invocations:1,verification:g.prior_failure_verification,exception_text_available:false},
 new_successful_comparisons:result.passed,comparison_result:{path:'comparison_results.json',...rawPin(fs.readFileSync(output))},
 accepted_source_comparisons_adopted:op.new_successful_comparisons,accepted_source_comparisons_replayed:0,Root_source_comparisons_adopted:252,Root_source_comparisons_replayed:0,Root_prior_failure_comparisons_adopted:28,Root_prior_failure_comparisons_replayed:0,
 next_binding_required:['Root permanently reserves/closes before its single original request.','Root preserves and hashes the complete original UTF8 before protocol inspection.','Independent raw-identity/workspace addendum remains required before decoder invocation.','Only subsequently published decoded receipts can establish compiler outcome.'],
 raw_and_workspace_binding_complete:false,Root_final_intake_gate_required:true,original_intake_owner:'Root',decoder_owner:'Root',
 original_provider_calls_by_reviewer:0,artifact_calls_by_reviewer:0,decoder_calls_by_reviewer:0,primary_calls_by_reviewer:0,compiler_calls:0,runtime_calls:0,proof_calls:0,fixture_calls:0,activation_calls:0,ref_mutations:0,
 full_kernel_acceptance:false,P196:'UNRESOLVED'
};
fs.writeFileSync(path.join(base,'independent_review.json'),JSON.stringify(review,null,2)+'\n',{flag:'wx'});
fs.writeFileSync(path.join(base,'reference_identities.json'),JSON.stringify(refs,null,2)+'\n',{flag:'wx'});
const files=[];
function walk(dir,rel=''){for(const e of fs.readdirSync(dir,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name))){const next=rel?rel+'/'+e.name:e.name;if(e.isDirectory())walk(path.join(dir,e.name),next);else if(!['publication_plan.json','FINAL_HANDOFF.json'].includes(next)){const raw=fs.readFileSync(path.join(dir,e.name));files.push({path:next,...rawPin(raw),already_published:next.startsWith('input/')||next.startsWith('reference/')});}}}
walk(base);
const plan={schema:'p196.factored.descriptor1.preintake_review_publication_plan.v1',parent_commit:expected.publication_commit,base_tree:expected.publication_tree,prefix:'reproduction/actual196_profile_factored_numeric_correspondence_41ada/original_descriptor1_compile_52030487557/independent_preintake',files};
fs.writeFileSync(path.join(base,'publication_plan.json'),JSON.stringify(plan,null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({checks:result.checks,passed:result.passed,failed:result.failed,review:rawPin(fs.readFileSync(path.join(base,'independent_review.json'))),files:files.length,new_unique_blobs:new Set(files.filter(v=>!v.already_published).map(v=>v.git_blob)).size}));
