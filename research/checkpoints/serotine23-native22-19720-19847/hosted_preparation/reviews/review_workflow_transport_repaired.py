#!/usr/bin/env python3
"""Independent static review. No producer import, generator, native command or network."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/scratch/2cf5071bbd4d/rup19720_19847/complete_interface/hosted_preparation')
M='be56cddd1243fec320bc2464e0e4a7570cdd32d1b6b93518fe643481da19301e'
P={'workflow.yml.disabled':'67522fce0dcf1ad7208fd765d69669e312977a1fe0d4fe96c6db1921a783a591','restore_inputs.py':'871a17db9e1ee985d942db0b01d638770182acb0af9c1b4a51e02b0f43d0c134','bounded_transport.py':'6ac2e0277130355705ff0e1e93668b7853e3ab5a5346aadb74bf04934f7408dc','common.py':'686462239265fc31543600e5143f12d4ec82089ade58678ebaa5d2b86de47aff'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 assert sha(R/'controls_manifest.json')==M
 m=json.loads((R/'controls_manifest.json').read_bytes())
 for name,pin in m['files'].items():
  p=R/name
  assert p.is_file() and not p.is_symlink() and p.stat().st_size==pin['bytes'] and sha(p)==pin['sha256'],name
 for name,pin in P.items():assert m['files'][name]['sha256']==pin
 w=(R/'workflow.yml.disabled').read_text();env=w.split('    env:\n',1)[1].split('    steps:\n',1)[0]
 assert 'runner.' not in env and 'P196_HOSTED_WORK:' not in env and 'P196_HOSTED_RESULTS:' not in env
 assert 'export P196_HOSTED_WORK="${RUNNER_TEMP}/p196-root23-hosted-work"' in w
 assert 'export P196_HOSTED_RESULTS="${RUNNER_TEMP}/p196-root23-hosted-results"' in w
 assert "with open(os.environ['GITHUB_ENV'],'a') as output:" in w
 assert 'if: ${{ always() }}' in w and 'path: ${{ env.P196_HOSTED_RESULTS }}' in w
 for n in [40,130,15]:assert f'        timeout-minutes: {n}\n' in w
 for name in ['restore_inputs.py','bounded_transport.py','common.py']:ast.parse((R/name).read_text())
 t=(R/'bounded_transport.py').read_text();at=-1
 for part in ['with deadline_guard(deadline):',"with partial.open('xb') as output:",'chunk=reader(chunk_size)','if count!=expected_bytes:raise SizeMismatch','if digest.hexdigest()!=expected_sha:raise HashMismatch',"checked({'path':str(partial),'bytes':expected_bytes,'sha256':expected_sha})",'os.replace(partial,path)',"checked({'path':str(path),'bytes':expected_bytes,'sha256':expected_sha})","state.update(status='PASSED_SIZE_AND_SHA256'"]:
  at=t.index(part,at+1)
 r=(R/'restore_inputs.py').read_text()
 for part in ['assert redirects<=4','return request(redirect,False,timeout,deadline,redirects+1)','min(ARTIFACT_DEADLINE,RESTORE_DEADLINE)','runtime_seconds=min(900,RESTORE_DEADLINE-time.monotonic()-15)','with deadline_guard(RESTORE_DEADLINE):main()','input_evidence/restoration_failure.json']:
  assert part in r
 assert 'shutil.copyfileobj' not in r
 assert json.loads((R/'activation.json').read_bytes())['enabled'] is False
 report={'schema':'p196-root23-hosted-workflow-transport-repaired-review-v1','status':'PASS_STATIC_WORKFLOW_AND_BOUNDED_TRANSPORT_REVIEW','controls_manifest_sha256':M,'manifest_file_count':len(m['files']),'manifest_bytes':sum(x['bytes'] for x in m['files'].values()),'reviewed_sources':{n:m['files'][n] for n in P}}
 report.update(FINDINGS)
 out=R/'reviews/workflow_transport_repaired_review.json'
 raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();tmp=out.with_suffix('.json.tmp');tmp.write_bytes(raw);assert tmp.read_bytes()==raw;tmp.replace(out)
 print(json.dumps({'path':str(out),'sha256':sha(out),'status':report['status']}))
FINDINGS={
 'resolved_initial_findings':['job-env-runner-context','artifact-transfer-bounded-recovery'],
 'workflow_review':{'runner_context_absent_from_job_env':True,'paths_exported_before_setup_python':True,'paths_written_to_GITHUB_ENV':True,'always_uploads_results':True,'restore_step_seconds':2400,'internal_restore_deadline_seconds':2250,'evidence_margin_seconds':150,'official_context_reference':'https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#context-availability'},
 'transport_review':{'maximum_attempts':3,'read1_chunk_bytes':65536,'fallback_read_bytes':16384,'socket_timeout_seconds':30,'shared_all_artifacts_budget_seconds':1200,'global_restoration_budget_seconds':2250,'redirect_bound':4,'github_authorization_not_forwarded':True,'nested_alarm_restores_outer_deadline':True,'partial_attempt_paths_distinct_from_final':True,'progress_interval_seconds':5,'progress_interval_bytes':8388608,'partial_bytes_and_sha_preserved_on_failure':True,'atomic_receipt_writes':True,'atomic_promotion_requires_exact_size_and_sha':True,'failure_identity_omits_signed_urls_and_tokens':True,'runtime_materialization_timeout_within_remaining_budget':True,'global_failure_record_precedes_rethrow':True},
 'pinned_actions_primary_sources':['https://github.com/actions/checkout/commit/11d5960a326750d5838078e36cf38b85af677262','https://github.com/actions/upload-artifact/commit/ea165f8d65b6e75b540449e92b4886f43607fa02'],
 'native_invocations':0,'workflow_dispatches':0,'restoration_invocations':0,'producer_generators_invoked':0,
 'limitations':['Static source review does not guarantee a future network transfer or hosted proof succeeds.','Producer synthetic tests were read but not rerun; they do not establish Lean acceptance.','Actions identity, stage ordering, dependency closure and immutable earlier acceptance preservation are assigned to the independent stage review.','Parent supplied peer failure run identifiers; this reviewer inspected corresponding source defects and repairs without retrieving those job logs.','No new Lean acceptance or P196 verdict is claimed.']}
if __name__=='__main__':main()
