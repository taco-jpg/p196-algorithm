from pathlib import Path
import hashlib,json,re

root=Path(__file__).resolve().parent
workspace=root.parent
module='P196.Direct196Nongrowth.FourHistoryOSixthCover'
source=root/'sources'/Path(module.replace('.','/')+'.lean')

def meta(path):
    path=Path(path);size=path.stat().st_size
    sha256=hashlib.sha256();blob=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    with path.open('rb') as stream:
        while chunk:=stream.read(1024*1024):sha256.update(chunk);blob.update(chunk)
    return {'path':str(path),'bytes':size,'sha256':sha256.hexdigest(),'git_blob':blob.hexdigest()}

closure={}
runtime=None
for directory in ['four-history-tail-nine-extension-native','four-history-tail-eighteen-native']:
    provider_root=workspace/directory
    plan=json.loads((provider_root/'PLAN.json').read_text())
    receipt=json.loads((provider_root/'RESULT.json').read_text())
    assert receipt['status']=='THREEPASS'
    if runtime is None:runtime=plan['runtime']
    entries=plan['accepted_closure']+[{'module':receipt['module'],'source':receipt['source'],
        'object':receipt['object'],'authority':str(provider_root/'RESULT.json')}]
    for entry in entries:
        if entry['module'] in closure:
            for kind in ['source','object']:
                for field in ['bytes','sha256','git_blob']:
                    assert closure[entry['module']][kind][field]==entry[kind][field],(entry['module'],kind,field)
        else:closure[entry['module']]=entry

for entry in closure.values():
    for kind in ['source','object']:
        actual=meta(entry[kind]['path'])
        for field in ['bytes','sha256','git_blob']:assert actual[field]==entry[kind][field],(entry['module'],kind,field)
    imports=[name for line in re.findall(r'^import (.+)$',Path(entry['source']['path']).read_text(),re.M) for name in line.split()]
    if 'imports' in entry:assert imports==entry['imports']
    entry['imports']=imports
    destination=root/'objects'/Path(entry['module'].replace('.','/')+'.olean')
    destination.parent.mkdir(parents=True,exist_ok=True)
    if destination.is_symlink():assert destination.resolve()==Path(entry['object']['path']).resolve()
    else:
        assert not destination.exists()
        destination.symlink_to(entry['object']['path'])
assert all(name=='Std' or name in closure for entry in closure.values() for name in entry['imports'])
for directory in ['audit','logs','original']:(root/directory).mkdir(exist_ok=True)

text=source.read_text()
def header(name):
    start=text.index('theorem '+name+'\n');end=text.index(' := by',start)
    return text[start:end].replace('theorem '+name,'example',1)
raw_name='raw_p_eight_forces_o_eighteen'
canonical_name='canonical_o100209_sixth_cover'
raw=header(raw_name)+' := by\n  exact '+raw_name+' p o P O hp hP hO hGrow h4 h5 hc5 hb4 hb5 hMap\n'
canonical=header(canonical_name)
canonical=canonical.replace('wordPrefix (columnSum o O) 6',
    '['+','.join('columnSum o O '+str(i) for i in range(6))+']')
canonical+=' := by\n  exact '+canonical_name+' n t hn ht r q p o R Q P O hr hq hp ho hO hWord hQGrowth\n'
audit=root/'audit/ImportedAudit.lean'
audit.write_text('import '+module+'\n'
    'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap\n'
    'open '+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'
    +raw+'\n'+canonical+'\n#print axioms '+raw_name+'\n#print axioms '+canonical_name+'\n')
original=root/'original/FourHistoryOSixthCover.lean'
if not original.exists():original.write_bytes(source.read_bytes())
for key in ['compiler','official_checker']:
    actual=meta(runtime[key]['path'])
    for field in ['bytes','sha256','git_blob']:assert actual[field]==runtime[key][field]
plan={'schema':'p196-four-history-o-sixth-first-native-v1','module':module,
    'source':meta(source),'audit':meta(audit),'accepted_closure':list(closure.values()),'runtime':runtime,
    'dependency_execution':0,'source_verification_status':'UNCOMPILED',
    'environment':{'LEAN_PATH':str(root/'objects'),'LEAN_SYSROOT':'/tmp/lean-4.19.0-linux'},
    'bounds':{'address_space_bytes':8*1024**3,'wall_seconds_per_stage':1200,'threads':1},
    'endpoints':[{'name':module+'.'+raw_name,'arguments':14},{'name':module+'.'+canonical_name,'arguments':19}],
    'new_inverse_or_rank_enumeration':0,'source_changes':0,
    'ownership':'root531, p196-531-o100209-sixth-column-two-arm-continuation/f1'}
(root/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
print(json.dumps({'source':plan['source'],'audit':plan['audit'],'accepted_providers':len(closure)},indent=2))
