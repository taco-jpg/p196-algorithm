import pathlib,json,hashlib
out=[]
def add(group,rel,p,expected):
 p=pathlib.Path(p);b=p.read_bytes();g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 assert g==expected,(str(p),g,expected)
 out.append({'relative':group+'/'+rel,'local_path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':g})
for group,path,sha in [
 ('MLowR4Preparation','/workspace/scratch/p196-root370-M2247-low-native-v113/continuation-checker-audit-r4-prepared-386/COMPLETE.remote.json','93b6cf524aeef500d311cf7f3cf2124e3ab49c9c'),
 ('MLowR4IndependentReview','/workspace/scratch/p196-388-MLow-R4-focused-review/publication-index/COMPLETE.json','0767fc26bcaaeaf278615f2c6c08c08ef26dca13'),
 ('MLowDisabledActivationTemplate','/workspace/scratch/p196-root370-M2247-low-native-v113/continuation-checker-audit-r4-prepared-386/activation-template/COMPLETE.remote.json','9dc01411052e221333264e11f91574e2d4c3dcbe'),
 ('N1122R1Preparation','/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115/recorded-stop-r1/publication-index/COMPLETE.json','80e165c5c8f510326336ab460a948b91eaee2606'),
 ('N1122R1IndependentReview','/workspace/scratch/p196-direct386-N1122-recorded-stop-R1-peer-v116/COMPLETE.remote.json','a8dc569ad96091dbc5ee00c4bfdfb12a9797d401')]:
 d=json.loads(pathlib.Path(path).read_text())
 for x in d['members']:add(group,x['name'],x['path'],x['git_blob'])
 add(group,'COMPLETE.json',path,sha)
print(json.dumps(out))
