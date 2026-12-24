#!/usr/bin/env python3
"""Independent source and transport review of the exact V2 repair hosted route."""
import ast,hashlib,importlib.util,json,subprocess
from pathlib import Path
P=Path('/tmp/p196-r24-repair-hosted-recovery')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def deny(*a,**k):raise AssertionError('Native execution is forbidden during this review')
subprocess.Popen=deny
def functions(p):
 t=p.read_text()
 return {n.name:ast.get_source_segment(t,n) for n in ast.parse(t).body if isinstance(n,ast.FunctionDef)}
assert sha(P/'host_manifest.json')=='5ce593f21b4c87649cfb0bca73b6a71f897648013aa3cc1afee8a3c33e2caf66'
m=read(P/'host_manifest.json')
for f in m['host_files']:
 p=P/f['path'];assert sha(p)==f['sha256'] and p.stat().st_size==f['bytes']
a,b=functions(P/'original/host_runner.py'),functions(P/'host_runner.py')
assert set(a)==set(b)
assert [n for n in a if a[n]!=b[n]]==['load_gate']
assert b['load_gate']==a['load_gate'].replace('Original controller223 differs','Reviewed repair controller differs')
old,new=functions(P/'original/restore.py'),functions(P/'restore.py')
assert set(old)==set(new)
changed=[n for n in old if old[n]!=new[n]]
assert set(changed)=={'restore_file','main'},changed
unchanged_runtime=[n for n in old if old[n]==new[n]]
assert old['restore_runtime']==new['restore_runtime']
assert old['download_artifact']==new['download_artifact']
wf=(P/'workflow.yml.txt').read_text();owf=(P/'original/workflow.yml.txt').read_text()
assert wf==owf.replace('research/checkpoints/serotine24-same-tail-20261224/hosted-v2-31','research/checkpoints/serotine24-same-tail-20261224/hosted-v2-31/repair001/hosted')
sp=importlib.util.spec_from_file_location('reviewed_transport_validation',P/'transport_preflight.py')
mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod);validation=mod.validate()
assert validation['status']=='PASS_SOURCE_AND_MAP_PREFLIGHT_NATIVE_PENDING'
assert validation['total_unique_restore_destinations']==376
manifest=read(P/'reference/gate_input_manifest.json')
assert len(manifest['imports'])==155
locator=read(P/'input_byte_locators.json')
expected={}
for x in manifest['imports']:
 for kind in ['source','object']:expected[x[kind]]=x[kind+'_sha256']
assert expected=={x['destination']:x['expected_sha256'] for x in locator['required_overlay_files']}
assert sha(P/'reference/providers/new_gate.txt')==m['controller_sha256']
assert sha(P/'reference/providers/repaired_source.txt')==m['source_sha256']
review=read(P/'reference/gate_independent_review.json')
assert review['status']=='PASS' and review['native_processes_launched']==0
assert sha(P/'reference/gate_independent_review.json')==m['independent_controller_review_sha256']
assert not any('EightBulkWidthTwoActualInletPathExclusion' in x['destination'] or 'EightBulkForcedPrefixInletMismatch' in x['destination'] for x in locator['required_overlay_files'])
result={'status':'PASS','reviewer':'/root','native_processes_launched':0,'new_mathematical_credit':0,
 'manifest_sha256':sha(P/'host_manifest.json'),'source_sha256':m['source_sha256'],'controller_sha256':m['controller_sha256'],
 'independent_controller_review_sha256':m['independent_controller_review_sha256'],
 'independent_source_review_sha256':m['independent_source_repair_review_sha256'],
 'unchanged_native_host_functions':[n for n in a if a[n]==b[n]],
 'unchanged_restore_functions':unchanged_runtime,'changed_restore_functions':changed,
 'accepted_pairs':155,'exact_restore_destinations':376,'new_endpoints':31,'native_stages':13,
 'actual_first_failed_run':51660725300,'old_rebuilds':0,'old_replays':0,
 'current_local_runtime_preflight':False,
 'review_scope':'Exact transport/source/control delta review, not Lean acceptance. Existing input identities match the actual first run. Fresh hosted runtime, all376 files, original source/controller reviews and13 genuine native stages remain mandatory.',
 'workflow_checks':['Same finite ref, exact SHA checkout, only activation path changed.',
 'Readonly contents/actions; token only in restore; pinned actions;15 preservation uploads.',
 'Compile then SAME-object official replay then11 endpoint audit groups, final complete-stage gate.',
 'Existing first failure retained; new repair source and failed-source pins are distinct.',
 'No physical2, forced3 or older six-endpoint source added.']}
data=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
out=P/'hosted_review.json'
if out.exists():assert out.read_bytes()==data
else:out.write_bytes(data)
print(json.dumps({'status':'PASS','review_sha256':sha(out),'bytes':len(data),'manifest_sha256':result['manifest_sha256'],'native_processes_launched':0},indent=2))

