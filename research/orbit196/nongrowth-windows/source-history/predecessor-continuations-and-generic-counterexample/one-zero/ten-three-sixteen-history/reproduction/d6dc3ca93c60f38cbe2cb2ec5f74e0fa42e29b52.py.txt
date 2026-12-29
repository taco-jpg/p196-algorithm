from pathlib import Path
import json,hashlib,os
B=Path('/workspace/scratch/p196-manager365-native-recovery/recovered158-construction/cp159-ten-three-sixteen')
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
E=json.loads((B/'physical-expected.json').read_text())
rows=[];corrections=[]
for name,want in E.items():
 p=B/name;b=p.read_bytes()
 if pin(b)!=want:
  assert name.startswith('full-inputs.part-') and b.endswith(b'\n') and pin(b[:-1])==want,(name,pin(b),want)
  with p.open('r+b') as f:f.truncate(len(b)-1)
  b=p.read_bytes();corrections.append({'file':name,'change':'Remove one patch-added terminal LF from an exact interior UTF-8 text part.','expected':want})
 assert pin(b)==want,(name,pin(b),want)
 assert not p.is_symlink() and p.stat().st_nlink==1
 p.chmod(0o444)
 rows.append({'filename':name,**want,'mode':oct(p.stat().st_mode&0o777),'single_link':True})
out={'schema':'p196.construction.cp159.author-physical-readback.v1','status':'PASS','rows':rows,'count':len(rows),'local_materialization_corrections':corrections,'source_changed':False,'native_repeated':False,'object_encodings_repeated':0,'object_decodes':0}
raw=json.dumps(out,indent=2)+'\n'
with (B/'physical-readback.json').open('x') as f:f.write(raw)
(B/'physical-readback.json').chmod(0o444)
print(raw,end='')
