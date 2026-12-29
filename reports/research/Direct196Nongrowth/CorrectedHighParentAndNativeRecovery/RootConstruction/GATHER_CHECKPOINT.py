import json,pathlib,hashlib
base='reports/research/Direct196Nongrowth/CorrectedHighParentAndNativeRecovery'
entries=[]
def add(group,rel,local,expected):
 p=pathlib.Path(local);b=p.read_bytes();g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();assert g==expected,(local,g,expected)
 entries.append({'path':base+'/'+group+'/'+rel,'mode':'100644','type':'blob','sha':g,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'local_path':str(p)})
r=pathlib.Path('/workspace/scratch/p196-388-O10911089-same-parent-source');d=json.loads((r/'publication-index/COMPLETE.json').read_text())
for m in d['members']:add('PParentSourceR1',m['path'],m['local_path'],m['pin']['git_blob'])
add('PParentSourceR1','COMPLETE.json',r/'publication-index/COMPLETE.json','1beaad760a861cb686ff9ade6d40b10839a24767')
add('PParentSourceR1','BINDING.json',r/'publication-index/BINDING.json','80e206bd728855884277307b12cd140b3b5dc01a')
r=pathlib.Path('/workspace/scratch/p196-direct386-original8-L-native-v105/closure-updates/JK-exact-frontier-r2');d=json.loads((r/'COMPLETE.remote.json').read_text())
for m in d['members']:add('JKClosureR2',m['path'],r/m['path'],m['blob'])
add('JKClosureR2','COMPLETE.json',r/'COMPLETE.remote.json','0af2841e284cb975fc71623d18cb2c003e365c26')
r=pathlib.Path('/workspace/scratch/p196-387-MHigh-controller-v2-v114/publication-index');d=json.loads((r/'INDEX.json').read_text())
for m in d['files']:add('MHighV2Disabled',m['capsule_path'],m['local_path'],m['pin']['git_blob'])
add('MHighV2Disabled','LOCAL_INDEX.json',r/'INDEX.json','77cc38d134e8d3c87cd1cdb2e52e4e3ca0515a50')
r=pathlib.Path('/workspace/scratch/p196-root370-M2247-low-native-v113/continuation-checker-audit-prepared-386');d=json.loads((r/'COMPLETE.remote.json').read_text())
for m in d['files']:add('MLowV1Disabled',m['path'],r/m['path'],m['blob'])
add('MLowV1Disabled','COMPLETE.json',r/'COMPLETE.remote.json','24f10230c811b530c021b906a603945cbcdf8889')
print(json.dumps({'base':base,'entries':entries,'count':len(entries),'bytes':sum(x['bytes'] for x in entries)}))
