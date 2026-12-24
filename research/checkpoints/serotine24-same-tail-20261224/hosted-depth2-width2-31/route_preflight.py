#!/usr/bin/env python3
"""Static/transport preflight only, with every subprocess launch prohibited."""
import ast, hashlib, json, subprocess
from pathlib import Path
from unittest.mock import patch
import yaml

ROOT=Path('/workspace/scratch/ee28969dc423');OUT=Path(__file__).resolve().parent
GATE=ROOT/'evidence/depth2_gate'
OLD=ROOT/'evidence/hosted_v2_run_51660725300/snapshot/hosted-packet'
def pin(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def read(p):return json.loads(p.read_text())
def functions(p):
 s=p.read_text();return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
manifest=read(OUT/'host_manifest.json');block_attempts=[]
for item in manifest['host_files']:
 p=OUT/item['path'];assert pin(p)['sha256']==item['sha256'] and p.stat().st_size==item['bytes']
def block(*a,**kw):
 block_attempts.append(repr(a));raise AssertionError('No native/subprocess execution permitted in route preparation.')
with patch.object(subprocess,'Popen',block):
 ns={'__name__':'depth2_transport_preflight_only','__file__':str(GATE/'gate.py')}
 exec(compile((GATE/'gate.py').read_bytes(),str(GATE/'gate.py'),'exec'),ns)
 config=ns['configuration']();inputs=ns['input_snapshot'](config)
 assert ns['dependency_gate']()['status']=='PASS' and config['independent_delta_review']['status']=='PASS'
 assert not ns['state_check'](config,inputs)
 specs=ns['stage_specs'](config)
 assert [len(v) for _,v in specs]==[8,0]+[3]*10+[1]
 assert not Path(config['target']['object']).exists()
assert not block_attempts
locators=read(OUT/'input_byte_locators.json');extra=read(OUT/'checkpoint_restore_map.json')
rows=locators['required_overlay_files']+extra['files'];by_destination={r['destination']:r for r in rows}
assert len(rows)==len(by_destination)==256 and locators['pair_count']==103
runtime_root=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime')
runtime_refs=[];required_refs=[]
for path,digest in inputs['files'].items():
 if Path(path).is_relative_to(runtime_root):runtime_refs.append(path);continue
 assert path in by_destination,(path,'No hosted byte locator')
 assert by_destination[path]['expected_sha256']==digest,path
 required_refs.append(path)
for row in rows:
 p=Path(row['destination']);assert p.is_file() and not p.is_symlink()
 assert pin(p)['sha256']==row['expected_sha256'] and p.stat().st_size==row['expected_bytes']
assert len(locators['required_overlay_files'])==206
assert all(row['actual_provider_bytes_read_and_matched'] for row in locators['required_overlay_files'])
assert not any('EightBulkWidthTwoPhysicalReturnExclusion' in p or 'EightBulkCompleteWidthContinuationV2.lean' in p for p in by_destination)
assert str(Path(config['target']['object'])) not in by_destination
old_restore,new_restore=functions(OLD/'restore.py'),functions(OUT/'restore.py')
runtime_functions=['SafeRedirect','download_artifact','member','restore_runtime']
assert all(old_restore[n]==new_restore[n] for n in runtime_functions)
old_wrapper,new_wrapper=functions(OLD/'host_runner.py'),functions(OUT/'host_runner.py')
assert old_wrapper['execute_stage']==new_wrapper['execute_stage']
assert new_wrapper['assert_complete']==old_wrapper['assert_complete'].replace('p196-isolated-hosted-v2','p196-isolated-hosted-depth2').replace(
 "'separate_six_included':False","'physical_return_consumer_included':False,'v2_source_included':False")
workflow=yaml.safe_load((OUT/'workflow.yml.txt').read_text())
trigger=workflow.get('on',workflow.get(True));assert set(trigger)=={'push'}
assert trigger['push']['branches']==['research/serotine24-depth2-width2-hosted-31-20261224']
assert trigger['push']['paths']==['research/checkpoints/serotine24-same-tail-20261224/hosted-depth2-width2-31/activation.json']
assert workflow['permissions']=={'contents':'read','actions':'read'}
assert workflow['concurrency']['cancel-in-progress'] is False
assert set(workflow['jobs'])=={'frozen-depth2'}
job=workflow['jobs']['frozen-depth2'];assert job['runs-on']=='ubuntu-24.04'
steps=job['steps'];native=[x for x in steps if x.get('id','').startswith('stage')]
assert [x['id'] for x in native]==['stage'+str(i).zfill(2) for i in range(13)]
assert all(x['if']=='${{ success() }}' and x['timeout-minutes']==23 for x in native)
assert all('continue-on-error' not in x for x in steps)
assert all('--index '+str(i)+' ' in x['run'] for i,x in enumerate(native))
collect=[x for x in steps if x.get('id','').startswith('collect_')]
upload=[x for x in steps if x.get('id','').startswith('upload_')]
assert len(collect)==len(upload)==15 and all('always()' in x['if'] for x in collect+upload)
assert all(x['uses']=='actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02' for x in upload)
assert steps[0]['uses']=='actions/checkout@11d5960a326750d5838078e36cf38b85af677262'
assert not (OUT/'activation.json').exists() and not (OUT/'hosted_review.json').exists()
result={'schema':'p196-depth2-hosted-source-transport-preflight-v1','status':'PASS_REVIEW_AND_AUTHORIZATION_PENDING',
 'manifest':pin(OUT/'host_manifest.json'),'wrapper':pin(OUT/'host_runner.py'),'restore':pin(OUT/'restore.py'),
 'controller':pin(GATE/'gate.py'),'independent_controller_review':pin(GATE/'delta_review.json'),
 'restored_file_count':256,'accepted_input_pairs':103,'input_snapshot_files':len(inputs['files']),
 'nonruntime_snapshot_files_with_exact_locators':len(required_refs),'runtime_snapshot_files':len(runtime_refs),
 'identical_prior_runtime_restoration_functions':runtime_functions,'wrapper_execute_stage_unchanged_from_reviewed_b1dc':True,
 'wrapper_full_gate_delta':'Only schema and explicit excluded-source labels change; all13-stage and same-object checks remain.',
 'workflow_native_stages':13,'workflow_always_collect_upload_pairs':15,
 'compile_printed_summaries':8,'imported_audited_theorems':31,'limits':manifest['limits'],
 'new_dependency_archives_created':0,'native_processes_launched':0,'subprocess_attempts':0,
 'graph_queries':0,'refs_changed':0,'jobs_dispatched':0,'proof_credit':0}
out=OUT/'route_preflight.json';out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'preflight':pin(out),'status':result['status'],'locators':len(required_refs),
                 'runtime_refs':len(runtime_refs),'native_processes_launched':0}))
