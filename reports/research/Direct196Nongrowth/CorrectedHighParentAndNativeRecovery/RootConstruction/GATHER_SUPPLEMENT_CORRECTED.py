import pathlib,json,hashlib
out=[]
def add(group,rel,p,expected):
 p=pathlib.Path(p);b=p.read_bytes();g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();assert g==expected,(str(p),g,expected)
 out.append({'relative':group+'/'+rel,'local_path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':g})
r=pathlib.Path('/workspace/scratch/p196-387-MHigh-controller-v3-v114/publication-index');d=json.loads((r/'INDEX.json').read_text())
for x in d['files']:add('MHighV3Disabled',x['capsule_path'],x['local_path'],x['pin']['git_blob'])
add('MHighV3Disabled','LOCAL_INDEX.json',r/'INDEX.json','70088edd6f379fd69faa28ece22559f49345db3e')
r=pathlib.Path('/workspace/scratch/p196-root370-M2247-low-native-v113/continuation-checker-audit-r2-prepared-386');d=json.loads((r/'COMPLETE.remote.json').read_text())
for x in d['files']:add('MLowR2Disabled',x['path'],r/x['path'],x['blob'])
add('MLowR2Disabled','COMPLETE.json',r/'COMPLETE.remote.json','d56d29e62fe8827f0c1ca3fde922b5d303927764')
r=pathlib.Path('/workspace/scratch/p196-388-MLow-disabled-continuation-peer/publication-index');d=json.loads((r/'INDEX.json').read_text())
for x in d['members']:add('MLowR2Peer',x['path'],x['local_path'],x['git_blob'])
for key in ['complete','binding']:add('MLowR2Peer',key.upper()+'.json',pathlib.Path('/workspace/scratch/ab208c869d0b/checkpoint115/MLowR2Peer')/(key.upper()+'.json'),d[key]['git_blob'])
r=pathlib.Path('/workspace/scratch/p196-direct386-MHigh-control-independent-v114');d=json.loads((r/'COMPLETE.remote.json').read_text())
print(json.dumps({'rows':out,'MHighPeerComplete':d}))
