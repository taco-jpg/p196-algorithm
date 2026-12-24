#!/usr/bin/env python3
"""Build exact immutable repair002 transport; never execute proof programs."""
import argparse, ast, copy, difflib, hashlib, json, re
from collections import Counter
from pathlib import Path
P=Path(__file__).resolve().parent
ROOT=Path('/workspace/scratch/ee28969dc423')
OLD=ROOT/'evidence/hosted_v2_repair_packet_recovered'
GATE=ROOT/'evidence/continuation_v2_repair002_gate'
PREFIX='research/checkpoints/serotine24-same-tail-20261224'
CHECKPOINT='b0bb953f38afa989c0f021d3da674029c9c4381d'
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def read(path): return json.loads(Path(path).read_text())
def write(path, data):
    path=Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists(): assert path.read_bytes()==data, 'Frozen bytes differ: '+str(path)
    else: path.write_bytes(data)
def save(path,value): write(path,(json.dumps(value,indent=2,sort_keys=True)+'\n').encode())
def functions(source): return {n.name:ast.get_source_segment(source,n) for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
parser=argparse.ArgumentParser();parser.add_argument('--gate-commit',required=True);args=parser.parse_args()
assert re.fullmatch('[a-f0-9]{40}',args.gate_commit)
config=read(GATE/'input_manifest.json');assembly=read(GATE/'assembly.json');review=read(GATE/'delta_review.json')
assert review['status']=='PASS' and review['controller_sha256']==sha(GATE/'gate.py')
assert review['source_sha256']==config['target']['source_sha256'] and review['input_manifest_sha256']==sha(GATE/'input_manifest.json')
assert review['assembly_sha256']==sha(GATE/'assembly.json') and review['endpoint_manifest_sha256']==sha(GATE/'endpoints.json')
providers={}
for row in read(P/'source_failure_provider_registry.json')['files']:
    providers.setdefault(row['sha256'],{'provider':'github_repository','repository':row['repository'],'commit':row['commit'],'path':row['path'],'archive_member_chain':[]})
for path in sorted(GATE.rglob('*')):
    if path.is_file() and '__pycache__' not in path.parts and 'overlay' not in path.parts:
        rel=str(path.relative_to(GATE));rel=rel+'.txt' if rel.endswith('.lean') else rel
        providers[sha(path)]={'provider':'github_repository','repository':'taco-jpg/p196-algorithm','commit':args.gate_commit,'path':PREFIX+'/hosted-v2-31/repair002/gate/'+rel,'archive_member_chain':[]}

extra=copy.deepcopy(read(OLD/'checkpoint_restore_map.json'))
rows={row['destination']:row for row in extra['files']}
for row in rows.values():
    row['verification']['provider_verification_provenance']='Exact original provider preserved; actual preceding hosted run restored all376 destinations successfully.'
def add(path, expected, role):
    path=Path(path);dest=str(path)
    if dest in rows:
        assert rows[dest]['expected_sha256']==expected
        return
    assert path.is_file() and sha(path)==expected, 'New current file differs: '+dest
    rows[dest]={'destination':dest,'expected_sha256':expected,'expected_bytes':path.stat().st_size,
      'locator':providers[expected],'required_for_controller':True,'roles':[role],
      'verification':{'current_destination_hash_verified':True,'current_immutable_plaintext_readback_verified':False,
       'provider_expected_sha_and_size_match':True,'provider_verification_provenance':'Exact published immutable source/failure or reviewed gate bytes; current local metadata hashed.'}}
for name in ['gate.py','assembly.json','input_manifest.json','endpoints.json','delta_review.json']:add(GATE/name,sha(GATE/name),'current_gate_binding')
source=Path(config['target']['source']);add(source,config['target']['source_sha256'],'sole_new_source')
compile_source=config['target']['compile_source']
rows[compile_source]={**copy.deepcopy(rows[str(source)]),'destination':compile_source,'roles':['sole_new_compile_source']}
rows[compile_source]['verification']['current_destination_hash_verified']=False
for row in config['preserved_history']:
    add(row['original'],row['sha256'],'preserved_original')
    add(row['snapshot'],row['sha256'],'preserved_snapshot')
extra['files']=sorted(rows.values(),key=lambda r:r['destination'])
extra.update(commit=args.gate_commit,controller_sha256=sha(GATE/'gate.py'),frozen_input_manifest_sha256=sha(GATE/'input_manifest.json'),
 frozen_source_sha256=config['target']['source_sha256'],file_count=len(rows),required_file_count=len(rows),
 total_destination_bytes=sum(r['expected_bytes'] for r in rows.values()),required_bytes=sum(r['expected_bytes'] for r in rows.values()),
 target_object_must_remain_absent_until_new_compile=config['target']['object'],
 allowed_repository_commits=sorted({r['locator']['commit'] for r in rows.values()}),
 repository_commit_file_counts=dict(Counter(r['locator']['commit'] for r in rows.values())),
 current_destination_files_verified=False,all_local_destination_bytes_verified=False,
 current_immutable_plaintext_provider_count=len({(r['locator']['commit'],r['locator']['path']) for r in rows.values() if not r['locator']['archive_member_chain']}),
 notes=['All prior66 transport rows are preserved as frozen provenance. New rows bind only repair002 and its exact failure/source-review history.',
        'The310 accepted source/object provider identities are unchanged. No new six-endpoint or width-two certificate is restored into this gate.'])
extra['locator_source_counts']={'prior_transport_rows':66,'new_repair002_rows':len(rows)-66}
extra.pop('provider_registry_sha256',None)
extra['source_failure_provider_registry_sha256']=sha(P/'source_failure_provider_registry.json')
loc=copy.deepcopy(read(OLD/'input_byte_locators.json'))
for row in loc['required_overlay_files']:
    module=Path(*row['module'].split('.'));ext='.lean' if row['role']=='source' else '.olean'
    row['previous_repair_destination']=row['destination'];row['destination']=str(GATE/'overlay'/module.with_suffix(ext))
    row['current_destination_files_verified']=False
expected_imports={entry[kind]:entry[kind+'_sha256'] for entry in config['imports'] for kind in ['source','object']}
actual_imports={row['destination']:row['expected_sha256'] for row in loc['required_overlay_files']}
assert len(loc['required_overlay_files'])==len(actual_imports)==310 and actual_imports==expected_imports
assert not set(actual_imports).intersection(rows)
loc.update(controller_sha256=sha(GATE/'gate.py'),frozen_source_sha256=config['target']['source_sha256'],
 frozen_input_manifest={'path':str(GATE/'input_manifest.json'),'sha256':sha(GATE/'input_manifest.json')},
 current_destination_files_verified=False,historical_actual_provider_verification_run=51667654234)
save(P/'input_byte_locators.json',loc)
extra['overlay_locator_map']={'path':'input_byte_locators.json','sha256':sha(P/'input_byte_locators.json'),'file_count':310,'pair_count':155}
save(P/'checkpoint_restore_map.json',extra)
write(P/'artifact_inventory.json',(OLD/'artifact_inventory.json').read_bytes())

wrapper=(OLD/'host_runner.py').read_text();new_wrapper=wrapper
for name,value in {'OUT':"ROOT / 'evidence/continuation_v2_repair002_gate'",'SOURCE_SHA':repr(config['target']['source_sha256']),'CONTROLLER_SHA':repr(sha(GATE/'gate.py')),'INPUT_SHA':repr(sha(GATE/'input_manifest.json'))}.items():
    new_wrapper,n=re.subn(r'^'+name+r' = .*$',name+' = '+value,new_wrapper,flags=re.M);assert n==1
assert functions(wrapper)==functions(new_wrapper)
write(P/'host_runner.py',new_wrapper.encode())
restore=(OLD/'restore.py').read_text()
new_restore,n=re.subn(r'^CHECKPOINTS=frozenset\(.*\)$','CHECKPOINTS=frozenset('+repr(extra['allowed_repository_commits'])+')',restore,flags=re.M);assert n==1
old_count="len(extra['files'])==66 and len(unique)==376"
assert old_count in new_restore
new_restore=new_restore.replace(old_count,"len(extra['files'])=="+str(len(rows))+" and len(unique)=="+str(len(rows)+310))
assert {k:v for k,v in functions(restore).items() if k!='main'}=={k:v for k,v in functions(new_restore).items() if k!='main'}
assert functions(restore)['main'].replace(old_count,"len(extra['files'])=="+str(len(rows))+" and len(unique)=="+str(len(rows)+310))==functions(new_restore)['main']
write(P/'restore.py',new_restore.encode())
workflow=(OLD/'workflow.yml.txt').read_text();assert workflow.count('/repair001/hosted')==2
write(P/'workflow.yml.txt',workflow.replace('/repair001/hosted','/repair002/hosted').encode())
for name,before,after in [('host_wrapper_delta.diff',wrapper,new_wrapper),('restore_delta.diff',restore,new_restore),('workflow_delta.diff',workflow,(P/'workflow.yml.txt').read_text())]:
    write(P/name,''.join(difflib.unified_diff(before.splitlines(keepends=True),after.splitlines(keepends=True),fromfile='repair001/'+name,tofile='repair002/'+name)).encode())
manifest=copy.deepcopy(read(OLD/'host_manifest.json'))
manifest.update(source_sha256=config['target']['source_sha256'],controller_sha256=sha(GATE/'gate.py'),input_manifest_sha256=sha(GATE/'input_manifest.json'),
 independent_controller_review_sha256=sha(GATE/'delta_review.json'),independent_source_repair_review_sha256=assembly['source_review']['sha256'],
 checkpoint_ancestry_commit=CHECKPOINT,checkpoint_source_commit=args.gate_commit,source_repair_checkpoint_commit=CHECKPOINT,
 latest_failed_run=51667654234,latest_failed_source_sha256='da454bd193ae43ec15a45625a7d56630421dac6c7296199bfe511b1075878e84',
 latest_failure_checkpoint_commit=CHECKPOINT,repair_output_path=str(GATE),restored_file_count=len(rows)+310,
 binding_revision='repair002',all43_previous_controller_functions_byte_identical=True,
 host_files=[{'path':name,'bytes':(P/name).stat().st_size,'sha256':sha(P/name)} for name in ['host_runner.py','restore.py','workflow.yml.txt','artifact_inventory.json','input_byte_locators.json','checkpoint_restore_map.json']])
save(P/'host_manifest.json',manifest)
validation={'schema':'p196-v2-repair002-transport-static-validation-v1','status':'PASS_STATIC_BYTE_BINDING_ONLY',
 'manifest_sha256':sha(P/'host_manifest.json'),'controller_sha256':sha(GATE/'gate.py'),'source_sha256':config['target']['source_sha256'],
 'restored_file_count':len(rows)+310,'additional_files':len(rows),'accepted_import_pairs':155,'endpoint_count':31,
 'all_host_wrapper_functions_byte_identical':True,'restore_main_only_exact_counts_changed':True,
 'runtime_and_extraction_functions_byte_identical':True,'workflow_only_packet_path_changed':True,
 'native_processes_launched':0,'proof_credit':0,'current_full_overlay_or_runtime_preflight_claimed':False,
 'missing_locators':[],'future5_or_successor6_scope_added':False}
save(P/'transport_map_validation.json',validation)
print(json.dumps(validation,indent=2))
