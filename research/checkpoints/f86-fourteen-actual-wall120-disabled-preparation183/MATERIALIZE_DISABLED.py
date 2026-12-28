import hashlib,json,os,pathlib
root=pathlib.Path(__file__).resolve().parent
spec=json.loads((root/'MATERIALIZATION_ALIASES.json').read_text())
def pin(path):
 n=path.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with path.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
records=[]
for row in spec['files']:
 src=pathlib.Path(row['source']);dst=root/row['file'];expected={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
 assert pin(src)==expected,str(src)
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():
  assert pin(dst)==expected,str(dst)
  method='existing_exact'
 else:
  os.link(src,dst);method='hardlink'
 assert pin(dst)==expected and (dst.stat().st_mode&0o777)==(src.stat().st_mode&0o777),str(dst)
 records.append({'file':row['file'],'source':str(src),'binding':expected,'permissions':dst.stat().st_mode&0o777,'method':method,'pass':True})
(root/'objects').mkdir(exist_ok=True)
report={'schema':1,'status':'PASS','files':records,'native_runs':0,'accepted_objects_copied':0,'source_or_runtime_modified':False}
(root/'LOCAL_MATERIALIZATION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':'PASS','files':len(records),'native_runs':0}))
