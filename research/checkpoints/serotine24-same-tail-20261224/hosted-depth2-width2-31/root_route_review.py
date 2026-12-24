#!/usr/bin/env python3
"""Independent source and transport review. No native execution is permitted."""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import yaml

ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = ROOT / 'evidence/depth2_hosted'
OLD = ROOT / 'evidence/hosted_v2_run_51660725300/snapshot/hosted-packet'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_text())

def functions(path):
    s = path.read_text()
    return {n.name: ast.get_source_segment(s,n) for n in ast.parse(s).body
            if isinstance(n,(ast.FunctionDef,ast.ClassDef))}

def forbidden(*args,**kwargs):
    raise AssertionError('Independent review must not execute a native subprocess')

subprocess.Popen = forbidden
manifest = read(OUT / 'host_manifest.json')
assert sha(OUT / 'host_manifest.json') == 'c45d9feffc0ded4b5e619a312639ad3e1797787cdebb2955fea8729b49459191'
for item in manifest['host_files']:
    path = OUT / item['path']
    assert sha(path) == item['sha256'] and path.stat().st_size == item['bytes']
old_runner,new_runner = functions(OLD/'host_runner.py'),functions(OUT/'host_runner.py')
assert old_runner['execute_stage'] == new_runner['execute_stage']
old_restore,new_restore = functions(OLD/'restore.py'),functions(OUT/'restore.py')
for name in ['SafeRedirect','download_artifact','member','restore_runtime']:
    assert old_restore[name] == new_restore[name]

sys.path.insert(0,str(OUT))
import host_runner as host
gate = host.load_gate()
plan,config,inputs,specs = host.prepared(gate)
assert plan['blockers'] == [] and plan['reuse'] == {}
assert len(inputs['imports']) == 103 and len(inputs['files']) == 274
assert [len(symbols) for _,symbols in specs] == [8,0]+[3]*10+[1]
assert not Path(config['target']['object']).exists()
rows = read(OUT/'input_byte_locators.json')['required_overlay_files'] + read(OUT/'checkpoint_restore_map.json')['files']
mapping = {r['destination']:r for r in rows}
assert len(rows) == len(mapping) == 256
runtime = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime')
for path,digest in inputs['files'].items():
    if Path(path).is_relative_to(runtime):
        continue
    assert mapping[path]['expected_sha256'] == digest
for path,row in mapping.items():
    target = Path(path)
    assert target.is_relative_to(ROOT) and '..' not in target.parts and not target.is_symlink()
    assert target.stat().st_size == row['expected_bytes'] and sha(target) == row['expected_sha256']
    assert len(row['locator']['archive_member_chain']) == 1
assert config['target']['object'] not in mapping
assert len([r for r in rows if Path(r['destination']).is_relative_to(gate.OVERLAY)]) == 207
assert sum(1 for p in inputs['files'] if Path(p).is_relative_to(runtime)) == 28

workflow = yaml.safe_load((OUT/'workflow.yml.txt').read_text())
trigger = workflow.get('on',workflow.get(True))
assert set(trigger) == {'push'}
assert trigger['push']['branches'] == ['research/serotine24-depth2-width2-hosted-31-20261224']
assert trigger['push']['paths'] == ['research/checkpoints/serotine24-same-tail-20261224/hosted-depth2-width2-31/activation.json']
assert workflow['permissions'] == {'contents':'read','actions':'read'}
assert workflow['concurrency']['cancel-in-progress'] is False
job = workflow['jobs']['frozen-depth2']
assert len(workflow['jobs']) == 1 and job['timeout-minutes'] == 360
steps = job['steps']
assert steps[0]['with']['ref'] == '${{ github.sha }}' and steps[0]['with']['persist-credentials'] is False
native = [x for x in steps if x.get('id','').startswith('stage')]
assert [x['id'] for x in native] == ['stage'+str(i).zfill(2) for i in range(13)]
assert all(x['if']=='${{ success() }}' and x['timeout-minutes']==23 for x in native)
assert all('--index '+str(i)+' ' in x['run'] for i,x in enumerate(native))
assert all('continue-on-error' not in x for x in steps)
assert [x.get('id') for x in steps if 'GH_TOKEN' in x.get('env',{})] == ['restore']
assert len([x for x in steps if x.get('id','').startswith('collect_')]) == 15
assert len([x for x in steps if x.get('id','').startswith('upload_')]) == 15

review = {
    'status':'PASS',
    'reviewer':'/root independent review of dependency_audit hosted depth2 route',
    'manifest_sha256':sha(OUT/'host_manifest.json'),
    'source_sha256':gate.SOURCE_SHA,
    'controller_sha256':sha(Path(gate.__file__)),
    'independent_controller_review_sha256':sha(gate.DELTA_REVIEW),
    'native_processes_launched':0,
    'graph_queries':0,
    'new_mathematical_credit':0,
    'runtime_restoration_functions_unchanged':['SafeRedirect','download_artifact','member','restore_runtime'],
    'stage_execution_function_unchanged_from_reviewed_b1dc':True,
    'restored_files':256,
    'accepted_input_pairs':103,
    'nonruntime_snapshot_files_covered':246,
    'runtime_snapshot_files':28,
    'sole_overlay_files_before_native':207,
    'ordered_stage_count':13,
    'strict_compile_printed_endpoints':8,
    'imported_audited_endpoints':31,
    'reviewed_controls':[
        'Exact703e target and unchanged f7a96 reviewed engine; no V2 or other new consumer source in overlay.',
        'Exact existing90 accepted pairs from original17787307302 and13 from529c carrier361; no new dependency archive or native input rebuild.',
        'Exact source/controller archivee8f88 at10f4; all246 nonruntime snapshot references have matching destination, size, hash and single-member locator.',
        'Pinned existing runtime archive and its extraction/redirect functions are byte-identical to the successful originalV2 restoration.',
        'Repository carriers admit only original361 and10f4 pins, exact bytes and members; paths with traversal or duplicate destinations fail closed.',
        'Fresh hosted roots required, no new target object restored, no existing stage preaccepted.',
        'Execution delegates every requested stage to original gate.run_stage, preserving accepted-success reuse and object-promotion recovery.',
        'Same-object replay and all31 imported audits remain mandatory; per-stage real deadlines, post-seal journals and1CPU/3GiB limits unchanged.',
        'One finite push branch/path trigger, pinned actions and exact commit checkout; token only in read-only restoration step.',
        '13 ordered native stages stop after failure;15 always-on evidence collection/upload opportunities preserve partial failures.',
        'Activation remains a separate explicit artifact requiring actual ownership/exclusivity references. No dispatch occurs in this review.'
    ]
}
output = OUT/'hosted_review.json'
assert not output.exists()
output.write_text(json.dumps(review,indent=2,sort_keys=True)+'\n')
host.check_manifest(OUT/'host_manifest.json')
assert not (OUT/'activation.json').exists()
print(json.dumps({'status':review['status'],'review_sha256':sha(output),'bytes':output.stat().st_size,
                  'native_processes_launched':0,'new_mathematical_credit':0},indent=2))
