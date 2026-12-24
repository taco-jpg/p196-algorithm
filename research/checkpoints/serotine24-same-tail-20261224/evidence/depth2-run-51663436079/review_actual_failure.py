#!/usr/bin/env python3
"""Audit original failed evidence; no proof process is executed."""
from pathlib import Path
import hashlib,json,re,subprocess
OUT=Path(__file__).resolve().parent
SNAP=OUT/'snapshot'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def forbid(*a,**k):raise AssertionError('No native execution in evidence review')
subprocess.Popen=forbid
assert sha(OUT/'original-final.zip')=='4ac897d9db165db8c74ee2e2f36e8fa269f6f8fef20bdd9ba0870f9578c9a883'
m=read(SNAP/'artifact_manifest.json')
assert m['github_run_id']=='51663436079'
assert m['github_sha']=='eb1b10c0e5c4b606ae82e5a39f3aeac5faa8c84a'
seen=set()
for r in m['files']:
 p=Path(r['snapshot']);assert not p.is_absolute() and '..' not in p.parts and str(p) not in seen
 seen.add(str(p));q=SNAP/p;assert q.stat().st_size==r['bytes'] and sha(q)==r['sha256']
assert len(seen)==75
assert {str(p.relative_to(SNAP)) for p in SNAP.rglob('*') if p.is_file()}==seen|{'artifact_manifest.json'}
fp=SNAP/'gate/attempts/compile/attempt001/final.json';f=read(fp)
assert f['module']==m['module'] and f['source_before_sha256']==f['source_after_sha256']==m['source_sha256']=='703ea3e02342a4e087a239ea399114dbd6af7e37f710334a549b8a980fd45d7f'
assert f['controller_sha256']==m['controller_sha256']=='f7a96e44674c73c7a8fae8476d88efc5cb909c238d5c06271b50a3d14be15363'
assert f['status']=='FAILED_OR_INCOMPLETE' and f['returncode']==1 and f['native_processes_started']==1 and f['stage']=='compile'
assert f['timed_out'] is False and f['execution_error'] is None
assert all(f[k] is False for k in ['deadline_overrun','collection_deadline_overrun','postcheck_deadline_overrun'])
assert f['inputs_before']['sha256']==f['inputs_after']['sha256']
origins={r['original']:SNAP/r['snapshot'] for r in m['files']}
for key in ['inputs_before','inputs_after']:
 assert sha(origins[f[key]['path']])==f[key]['sha256']
assert read(origins[f['inputs_before']['path']])==read(origins[f['inputs_after']['path']])
assert f['stage_started_monotonic']<=f['child_started_monotonic']<=f['wait_started_monotonic']<=f['child_collected_monotonic']<=f['completed_monotonic']<=f['stage_deadline_monotonic']
assert abs(f['stage_deadline_monotonic']-f['stage_started_monotonic']-1200)<1e-6
assert not list(SNAP.rglob('*.olean'))
assert not list((SNAP/'gate/attempts').rglob('success.json'))
assert not (SNAP/'gate/hosted_full_gate_acceptance.json').exists()
native=SNAP/'gate/attempts/compile/attempt001/native.log';assert sha(native)==f['log_sha256']
log=native.read_text();errors=[s for s in log.splitlines() if ': error:' in s]
assert len(errors)==1 and 'List.length_eq_zero' in errors[0] and 'List.length_eq_zero_iff' in errors[0] and 'sorryAx' not in log
pairs=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
assert len(pairs)==8
axioms={name:[v.strip() for v in values.split(',') if v.strip()] for name,values in pairs}
assert set(axioms)==set(f['symbols']) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in axioms.values())
review={'status':'ACTUAL_FAILURE_REVIEW_PASS_NO_THEOREM_ACCEPTANCE','reviewer':'researcher24/root',
 'artifact_id':17800345329,'archive_sha256':sha(OUT/'original-final.zip'),'archive_bytes':(OUT/'original-final.zip').stat().st_size,
 'run_id':51663436079,'job_id':159698007823,'candidate':m['github_sha'],'source_sha256':m['source_sha256'],'controller_sha256':m['controller_sha256'],
 'manifest_members_verified':75,'archive_members_verified':76,'original_receipt_sha256':sha(fp),'native_log_sha256':sha(native),
 'actual_native_processes':1,'actual_exit_code':1,'actual_elapsed_seconds':f['elapsed_seconds'],'deadline_overruns':False,
 'before_after_inputs_unchanged':True,'single_observed_error':errors[0],'printed_summary_axioms':axioms,
 'actual_new_objects':0,'actual_accepted_stages':0,'new_mathematical_credit':0,'review_native_processes_launched':0,'review_graph_queries':0,
 'repair_obligation':'Replace deprecated List.length_eq_zero.mp by List.length_eq_zero_iff.mp, preserve31 statements/24 domains and original703e; review exact revised source/control pins before retry.'}
target=OUT/'actual_failure_review.json';assert not target.exists();target.write_text(json.dumps(review,indent=2,sort_keys=True)+'\n')
print(json.dumps({'review_sha256':sha(target),'bytes':target.stat().st_size,'status':review['status'],'archive_members':76,'native_runs_in_review':0},indent=2))
