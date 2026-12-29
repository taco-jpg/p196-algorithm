import pathlib,json,hashlib
out=[]
def add(group,rel,p,expected):
 p=pathlib.Path(p);b=p.read_bytes();g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();assert g==expected,(str(p),g,expected)
 out.append({'relative':group+'/'+rel,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':g})
r=pathlib.Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115/attempt3-correct-unused-labels/publication-index');d=json.loads((r/'INDEX.json').read_text())
for x in d['files']:add('PNativeComplete',x['capsule_path'],x['local_path'],x['pin']['git_blob'])
add('PNativeComplete','LOCAL_INDEX.json',r/'INDEX.json','26476d20397fb1fae7501e49562b5c9e29403931')
r=pathlib.Path('/workspace/scratch/p196-root370-M2247-low-native-v113/continuation-checker-audit-r3-prepared-386');d=json.loads((r/'COMPLETE.remote.json').read_text())
for x in d['files']:add('MLowR3Disabled',x['path'],r/x['path'],x.get('git_blob',x.get('blob')))
add('MLowR3Disabled','COMPLETE.json',r/'COMPLETE.remote.json','d398127ddab07ca0f62cfff3a112e16ac1a7a324')
r=pathlib.Path('/workspace/scratch/p196-direct386-MHigh-control-independent-v114');d=json.loads((r/'COMPLETE.remote.json').read_text())
for x in d['files']:add('MHighV3Peer',x['path'],r/x['path'],x['git_blob'])
add('MHighV3Peer','COMPLETE.json',r/'COMPLETE.remote.json','91c2e7fb3b83a10ce5ef1c79808099fd0fe1fef9')
print(json.dumps(out))
