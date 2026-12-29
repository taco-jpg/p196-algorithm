import copy
import hashlib
import json
import pathlib
import re

HERE=pathlib.Path(__file__).resolve().parent
ROOT=HERE.parent
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def fp(p):return pin(pathlib.Path(p).read_bytes())
def dump(p,v):p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
base=json.loads((ROOT/'fwd-ten-removal-serotine651/NATIVE_MANIFEST.json').read_text())
closure_path=ROOT/'eighteen-eight-small-independent-review/ACCEPTED_IMPORT_CLOSURE.json'
closure=json.loads(closure_path.read_text())
providers=closure['accepted_providers']
assert len(providers)==26
modules={x['module'] for x in providers}
files=[];physical=[]
for row in providers:
    assert set(row['imports'])<=modules|{'Std','Lean','Init'}
    for role in ['source','object']:
        spec=row[role];actual=fp(spec['path'])
        assert all(actual[k]==spec[k] for k in actual),(row['module'],role)
        files.append({'path':spec['path'],**actual})
        physical.append({'module':row['module'],'role':role,'path':spec['path'],**actual})
runtime_manifest='/workspace/scratch/02f47ca1bccf/p196-root95-ci/M199-accepted-original/runtime/runtime_manifest.json'
assert fp(runtime_manifest)['git_blob']=='d392341c9f9b15cef158bac0b339345a934ddbd8'
files.append({'path':runtime_manifest,**fp(runtime_manifest)})
specs=[
 ('fwd-continuation-rows','FwdW3ContinuationRows','rows','1b170a54e312e652c7bbb718ba6caf16fe0d3a8a','644f6c9bca12455f3190b7cc09066021b6eb1c66','752b43d3cd0aa295bc2228aec83db5e2de97709c','actual196-fwd-w3-continuation-rows'),
 ('eighteen-eight-small','EighteenEightSmallExclusion','early','c490dce107cb83a0aafd81e9621511f14ccd8f27','47257006c77fa463609e5212e1d2cf64b2848531','087020d6e4211250d5616a27fd7630588317e99c','actual196-eighteen-eight-small-exclusion')
]
targets=[]
available=set(modules)
for folder,short,genuine,source_commit,review_commit,review_blob,prefix in specs:
    packet=ROOT/folder;api=json.loads((packet/'API_BINDINGS.json').read_text())
    source_path=packet/(short+'.lean');audit_path=packet/'ImportedAudit.lean'
    assert fp(source_path)==api['source'] and fp(audit_path)==api['audit']
    review_path=HERE/(genuine+'_genuine.json');review=json.loads(review_path.read_text())
    assert fp(review_path)['git_blob']==review_blob
    assert review['status']=='SOURCE_API_PASS_NATIVE_PENDING'
    assert all(review['source'][k]==api['source'][k] for k in api['source'])
    assert all(review['audit'][k]==api['audit'][k] for k in api['audit'])
    source=source_path.read_text();audit=audit_path.read_text()
    imports=[x for line in source.splitlines() if line.startswith('import ') for x in line[7:].split()]
    assert set(imports)<=available|{'Std','Lean','Init'}
    types=dict(re.findall(r'^theorem\s+(\w+)(.*?) := by',source,re.M|re.S))
    assert len(types)==len(api['endpoints'])==2
    for ep in api['endpoints']:
        assert ep['raw_type']==types[ep['name'].rsplit('.',1)[1]]
        assert 'example'+ep['raw_type']+' := by\n  exact '+ep['name']+(' '+' '.join(ep['callers']) if ep['callers'] else '') in audit
    for path in [source_path,audit_path,review_path]:files.append({'path':str(path),**fp(path)})
    targets.append({'module':api['module'],'kind':'FIRST_NATIVE_AFTER_DISTINCT_COMPLETE_SOURCE_REVIEW','source':api['source'],'audit':api['audit'],'endpoints':api['endpoints'],'source_api_review_status':'SOURCE_API_PASS_NATIVE_PENDING','current_source_commit':source_commit,'independent_source_review':review_commit,'review_blob':review_blob,'source_origin':{'commit':source_commit,'path':'research/checkpoints/'+prefix+'/'+short+'.lean'},'audit_origin':{'commit':source_commit,'path':'research/checkpoints/'+prefix+'/ImportedAudit.lean'},'same_cohort_pending_dependencies':sorted(set(imports)-modules-{'Std','Lean','Init'})})
    available.add(api['module'])
unique={}
for row in files:
    if row['git_blob'] in unique:assert all(unique[row['git_blob']][k]==row[k] for k in ['bytes','sha256','git_blob'])
    else:unique[row['git_blob']]=row
extra={'schema':'p196-local-native-extra-inputs-v1','files':list(unique.values())}
dump(HERE/'LOCAL_EXTRA_INPUTS.json',extra)
keys=['schema','execution_kind','repository','runtime','local_runtime','local_reuse_inputs','allowed_axioms','execution_controller']
manifest={k:copy.deepcopy(base[k]) for k in keys}
manifest.update({'providers':providers,'targets':targets,'local_extra_inputs':{'path':str(HERE/'LOCAL_EXTRA_INPUTS.json'),**fp(HERE/'LOCAL_EXTRA_INPUTS.json')},'accepted_provider_builds':0,'accepted_provider_replays':0,'source_status':'SOURCE_API_PASS_NATIVE_PENDING','prior_accepted_targets_selected_again':[],'continuation':{'purpose':'Original finite lookups followed by actual early/late exclusions for1883,18812,5315','accepted_provider_closure':fp(closure_path),'same_cohort_order':[x['module'] for x in targets],'old_runtime_paths_preserved':True,'runtime_cache_rebase_pending':True},'native_retry_policy':{'all_targets_first_execution':True,'controller_unchanged':True,'wall_seconds_per_stage':900,'cpu_seconds':300,'address_space_bytes':3*1024**3}})
assert fp(ROOT/'root-inputs/accounting_controller.py')['git_blob']=='c095a93d649ea71a8e2237e81098730a23c95fbe'
dump(HERE/'MANIFEST_ORIGINAL_RUNTIME.json',manifest)
receipt={'schema':'p196-exact-native-preparation-v1','status':'SOURCE_API_PASS_NATIVE_PENDING','provider_count':26,'physical_roles':physical,'source_count':2,'endpoints':4,'caller_count':12,'genuine_reports':[{'key':x[2],'commit':x[4],**fp(HERE/(x[2]+'_genuine.json'))} for x in specs],'manifest':fp(HERE/'MANIFEST_ORIGINAL_RUNTIME.json'),'extra':fp(HERE/'LOCAL_EXTRA_INPUTS.json'),'native_invocations':0,'accepted_provider_builds':0,'accepted_provider_replays':0,'byte_copies':0,'runtime_cache_rebase_pending':True}
dump(HERE/'PREPARATION.json',receipt)
print(json.dumps({'status':receipt['status'],'provider_count':26,'physical_roles':len(physical),'data_lookups':len(unique),'manifest':receipt['manifest'],'extra':receipt['extra']}))
