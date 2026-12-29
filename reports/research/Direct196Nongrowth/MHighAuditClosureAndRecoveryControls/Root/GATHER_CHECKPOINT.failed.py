import pathlib,json,hashlib
out=[]
def add(group,rel,p,expected):
 p=pathlib.Path(p);b=p.read_bytes();g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();assert g==expected,(str(p),g,expected)
 out.append({'relative':group+'/'+rel,'local_path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':g})
r=pathlib.Path('/workspace/scratch/p196-387-MHigh-audit-continuation-v115/publication-index');d=json.loads((r/'INDEX.json').read_text())
for x in d['files']:add('MHighComplete',x['capsule_path'],x['local_path'],x['pin']['git_blob'])
add('MHighComplete','LOCAL_INDEX.json',r/'INDEX.json','ff1d50a3879d08e082e031ab43012cce6e7144f4')
r=pathlib.Path('/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115');d=json.loads((r/'publication-index/INDEX.json').read_text())
for x in d['members']:
 if not x['accepted_provider_reference']:add('N1122PreparationHeld',x['path'],x['local_path'],x['git_blob'])
for key in ['complete','binding']:add('N1122PreparationHeld',key.upper()+'.json',r/d[key]['path'],d[key]['git_blob'])
r=pathlib.Path('/workspace/scratch/p196-direct386-N1122-control-independent-v115');d=json.loads((r/'COMPLETE.remote.json').read_text())
for x in d['members']:add('N1122IndependentHold',x['name'],x['path'],x['git_blob'])
add('N1122IndependentHold','COMPLETE.json',r/'COMPLETE.remote.json','81bcf7314b9553296179c670b2fb18a65bd6ef7b')
r=pathlib.Path('/workspace/scratch/p196-388-MLow-R3-focused-review');d=json.loads((r/'publication-index/COMPLETE.json').read_text())
for x in d['members']:add('MLowR3IndependentHold',x['path'],x['local_path'],x['git_blob'])
add('MLowR3IndependentHold','COMPLETE.json',r/'publication-index/COMPLETE.json','39fc7982ceb5c0980b49fc93d3d3c82c6142ba7f')
add('MLowR3IndependentHold','BINDING.json',r/'publication-index/BINDING.json','8dc5a8ba4ea2f5533f1cc6dfda26baad99383269')
print(json.dumps(out))
