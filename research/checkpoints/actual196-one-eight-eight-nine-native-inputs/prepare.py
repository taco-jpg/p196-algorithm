from pathlib import Path
import copy,hashlib,json,re

out=Path(__file__).resolve().parent
root=out.parent
base_path=root/'root-inputs/REVIEWED_REPAIR_MANIFEST.json'
base=json.loads(base_path.read_text())
manifest=copy.deepcopy(base)
api=json.loads((root/'1889-incoming/API_BINDINGS.json').read_text())
accepted=root/'repaired-current-native-run-2/p196-root95-evidence/targets/TenSevenTenGrowingSelection'
result=json.loads((accepted/'RESULT.json').read_text())
assert result['accepted'] and len(result['stages'])==3
assert all(s['status']=='PASS' and s['providers_unchanged'] and s['inputs_unchanged'] for s in result['stages'])

def pin(p):
    b=p.read_bytes()
    return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
        'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,obj):
    p.write_text(json.dumps(obj,indent=2)+'\n')
    return pin(p)
def check(spec):
    actual=pin(Path(spec['path']))
    assert all(actual[k]==spec[k] for k in ['bytes','sha256','git_blob']),spec['path']
    return actual

provider={'module':result['module'],
    'imports':['P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion'],
    'source':pin(root/'root-inputs/TenSevenTenGrowingSelection.lean'),
    'object':pin(accepted/'objects/P196/Actual196NongrowthAdjacency/TenSevenTenGrowingSelection.olean'),
    'acceptance':{'status':result['status'],
        'commit':'aab3c82f53569cd737c22cf633323b382928712b',
        'path':'research/checkpoints/actual196-ten-seven-ten-growing-selection/native/RESULT.json',
        'result_pin':pin(accepted/'RESULT.json'),
        'source_api_review':'49ff95304c154f1b130391ef875ef8349c31066b'}}
assert provider['source']['git_blob']==result['source']['git_blob']=='773a1687312de5e4fea8dbc080581ee8a015eae4'
assert provider['object']['git_blob']==result['object']['git_blob']=='bf0eec0f6eb7513ec7b756fe3da3f0bb7fa8a830'
assert provider['module'] not in {x['module'] for x in manifest['providers']}
manifest['providers'].append(provider)
target={'module':'P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming',
    'kind':'FIRST_NATIVE_SAME_1889_INCOMING',
    'source':pin(root/'1889-incoming/OneEightEightNineIncoming.lean'),
    'audit':pin(root/'1889-incoming/ImportedAudit.lean'),
    'endpoints':api['endpoints'], 'source_api_review_status':'PASS',
    'source_api_review':'04022bda90d9c939098e2a8056b70d23ffb5ffa5',
    'source_api_review_receipt':{'path':'research/checkpoints/actual196-one-eight-eight-nine-independent-review/COMBINED_REVIEW.json',
      'bytes':75333,'git_blob':'4b08f4e8427d0ca58df8c26d98375ef3e0dfa7cd',
      'sha256':'661c8afe99eb8d39fd5ce5700789788f68a5a5b3ac9aba153bd01cd709b5b33f','fresh_checks':65}}
for role in ['source','audit']:
    assert all(target[role][k]==api[role][k] for k in ['bytes','sha256','git_blob'])
manifest['targets']=[target]
manifest['source_status']='INDEPENDENT_SOURCE_API_PASS_NATIVE_PENDING'
manifest['native_retry_policy']='FIRST_NATIVE'
extra=json.loads(Path(base['local_extra_inputs']['path']).read_text())
by_path={x['path']:x for x in extra['files']}
added=[]
for spec in [provider['source'],provider['object'],target['source'],target['audit']]:
    check(spec)
    if spec['path'] in by_path:
        assert by_path[spec['path']]==spec
    else:
        extra['files'].append(spec)
        by_path[spec['path']]=spec
        added.append(spec)
manifest['local_extra_inputs']=save(out/'LOCAL_EXTRA_INPUTS.json',extra)
manifest_pin=save(out/'MANIFEST.json',manifest)
checks=[check(p[role]) for p in manifest['providers'] for role in ['source','object']]
assert manifest['providers'][:-1]==base['providers']
assert target['endpoints']==api['endpoints']
for key in ['runtime','local_runtime','local_reuse_inputs','allowed_axioms','execution_controller','accepted_provider_builds','accepted_provider_replays']:
    assert manifest[key]==base[key],key
record={'status':'DATA_PREPARATION_PASS_NO_NATIVE','manifest':manifest_pin,
    'extra':pin(out/'LOCAL_EXTRA_INPUTS.json'),'source_api_review':target['source_api_review'],
    'provider_count':len(manifest['providers']),'physical_provider_roles_checked':len(checks),
    'old135_provider_rows_literal':True,'accepted_provider_builds':0,'accepted_provider_replays':0,
    'full_types_literal':True,'extra_added':added,'new_actual_accepted_provider':provider,
    'full_type_bytes':[len(e['raw_type'].encode()) for e in target['endpoints']],
    'caller_counts':[len(e['callers']) for e in target['endpoints']]}
save(out/'PREPARATION_RESULT.json',record)
print(json.dumps({k:record[k] for k in ['status','manifest','extra','provider_count','physical_provider_roles_checked','full_type_bytes','caller_counts']}))
