from pathlib import Path
import ast, hashlib, json, os, shutil

root=Path(__file__).resolve().parent
author=Path('/workspace/scratch/uniform-original17-compact-recovery-0001')
packet=author/'packet'
assert not (root/'INPUT_BINDINGS.json').exists()

def pin(p):
    p=Path(p); n=p.stat().st_size; sha=hashlib.sha256(); git=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''): sha.update(b); git.update(b)
    return {'bytes':n,'sha256':sha.hexdigest(),'git_blob_sha1':git.hexdigest(),'mode':'100644'}
def dump(p,v):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('x') as f: f.write(json.dumps(v,indent=2)+'\n')

plan=json.loads((author/'INPUT_OVERLAY_PLAN.json').read_text())
boundary=json.loads((packet/'CURRENT_ORIGINAL_BOUNDARY.json').read_text())
old=json.loads(Path('/workspace/scratch/root468-return40-twelve-rows50-replacement-native-0001/INPUT_BINDINGS.json').read_text())
assert plan['total']==len(plan['rows'])==228
objects=root/'objects'; source=root/'source'; objects.mkdir(); source.mkdir()
input_rows=[]
for item in plan['rows']:
    original=Path(item['source_path']); expected=item['current_fingerprint']
    assert pin(original)==expected
    for key,value in item['binding'].items(): assert expected[key]==value
    target=objects/item['relative_path']; target.parent.mkdir(parents=True,exist_ok=True); assert not target.exists()
    try: os.link(original,target); method='hardlink'
    except OSError: shutil.copyfile(original,target); method='exact_copy'
    assert pin(target)==expected
    input_rows.append({'relative_path':item['relative_path'],'path':str(target),'source_path':str(original),
                       'binding':expected,'permissions':target.stat().st_mode&0o777,'method':method,'authority':item['authority']})
assert sum(x['relative_path']=='P196/Foundations/LychrelDigitSums.olean' for x in input_rows)==1
module=boundary['module']; core='Original17CheckedExitWitnessPorts'
destinations={'core':core+'.lean','witness_literal_bridge':'Original17CheckedExitWitnessPortsLiteralBridge.lean',
              'source':module.replace('.','/')+'.lean','audit':'FullTypeAudit.lean'}
sources={}
for key,relative in destinations.items():
    meta=boundary[key]; original=packet/meta['file']; expected={k:meta[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    assert pin(original)==expected
    target=source/relative;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(original,target)
    assert pin(target)==expected
    sources[key]={'path':str(target),'relative_path':relative,'binding':expected}
runtime=old['runtime_and_standard'];assert len(runtime)==1476
for item in runtime:
    assert pin(item['path'])=={k:item[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    assert Path(item['path']).stat().st_mode&0o777==item['permissions']
assert 1 in os.sched_getaffinity(0)
runtime_root=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
inputs={'schema':1,'source_commit':'e252c346652c4aba23de979da54ba6b0e04a3c6e',
        'source_readback':'ba5839cd8f348f20d0000e6df33a4f81a51f0147',
        'module':module,'core_module':core,'endpoint':boundary['endpoint'],
        'objects':input_rows,'sources':sources,'runtime_and_standard':runtime,
        'search_path':{'LEAN_PATH':str(objects)+':'+str(runtime_root/'lean4/lib/lean'),
                       'LD_LIBRARY_PATH':str(runtime_root/'lean4/lib/lean'),
                       'PATH':str(runtime_root/'lean4/bin')+':/usr/bin:/bin'},
        'original_binders':17,'original_premises':14,'conclusion_implications':5,'new_premises':0,
        'whole5145_runtime_equivalence_claimed':False,'native_processes_started':0}
dump(root/'INPUT_BINDINGS.json',inputs)
dump(root/'PRIOR_ATTEMPT_HISTORY.json',{'scope':'original153 same-theorem recovery','ceiling_seconds':'1200',
    'prior_consumed_seconds':'657.473090396997596','remaining_seconds':'542.526909603002404',
    'original_failure':'196969d128e8b079788471233af1dd864ee9c42b',
    'diagnostic_failure':'90fd04de649073acd0ead689279910b05cdb84eb','past_failure_cause':'UNESTABLISHED','reset':False})
dump(root/'DISABLED_AUTHORITY.json',{'native_enabled':False,'reason':'Pending independent source review and exact Root controls/publication review',
    'native_processes_started':0,'source_commit':inputs['source_commit']})
for name in ['INPUT_OVERLAY_PLAN.json','SEQUENTIAL_NATIVE_PLAN.json']:
    shutil.copyfile(author/name,root/name)
ast.parse((root/'verify_six_stages.py').read_text())
dump(root/'PREPARATION.json',{'status':'PASS_DATA_ONLY_PREPARATION','project_and_foundation_objects':228,
    'separate_project_objects':227,'foundation_objects':1,'standard_objects':1471,'runtime_components':5,
    'source_files':4,'objects_unchanged':True,'native_processes_started':0,'source_commit':inputs['source_commit'],
    'inputs':pin(root/'INPUT_BINDINGS.json'),'runner':pin(root/'verify_six_stages.py'),'P196':'UNDECIDED'})
print(json.dumps({'status':'PASS_DATA_ONLY_PREPARATION','objects':228,'standard':1471,'runtime':5,'sources':4,'native':0}))
