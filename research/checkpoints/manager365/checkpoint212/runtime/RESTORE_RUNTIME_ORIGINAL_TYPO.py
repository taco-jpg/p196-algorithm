import pathlib,json,tarfile,hashlib,os,posixpath,stat,time
B=pathlib.Path('/workspace/scratch/da84c8fe8002/p196-recovery211/runtime-parts')
D=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
assert not D.exists(),'Fresh runtime destination required'
D.mkdir(parents=True)
v=json.loads((B/'files_manifest.json').read_text());expected={r['path']:r for r in v['files']};assert len(expected)==len(v['files'])
seen=set();beg=time.monotonic()
with tarfile.open(B/'runtime.tar.gz','r|gz') as tf:
 for t in tf:
  n=posixpath.normpath(t.name)
  assert n==t.name and not n.startswith('/') and '..' not in pathlib.PurePosixPath(n).parts and n in expected and n not in seen,n
  r=expected[n];p=D/n
  assert os.path.commonpath([str(D),str(p.parent.resolve())])==str(D),n
  p.parent.mkdir(parents=True,exist_ok=True)
  if r['kind']=='directory':
   assert t.isdir(),n;p.mkdir(exist_ok=True);os.chmod(p,r['mode'])
  elif r['kind']=='symlink':
   assert t.issym() and t.linkname==r['archived_target'],n
   target=pathlib.Path(t.linkname);assert not target.is_absolute(),n
   assert os.path.commonpath([str(D),str((p.parent/target).resolve())])==str(D),n
   os.symlink(t.linkname,p)
  elif r['kind']=='file':
   assert t.isfile() and t.size==r['bytes'],n
   H=hashlib.sha256();sz=0
   with tf.extractfile(t) as f,p.open('xb') as o:
    while chunk:=f.read(4*1024*1024):o.write(chunk);H.update(chunk);sz+=len(chunk)
   assert sz==r['bytes'] and H.hexdigest()==r['sha256'],n
   os.chmod(p,r['mode'])
  else:raise AssertionError(r['kind'])
  seen.add(n)
assert seen==set(expected)
selected=[]
for rel in ['lean4/bin/lean','checker/.lake/build/bin/lean4checker','lean4/lib/lean/libleanshared.so']:
 p=D/rel
 H=hashlib.sha256();G=hashlib.sha1();sz=p.stat().st_size;G.update(('blob '+str(sz)+'\0').encode())
 with p.open('rb') as f:
  while chunk:=f.read(4*1024*1024):H.update(chunk);G.update(chunk)
 selected.append({'path':str(p),'bytes':sz,'sha256':H.hexdigest(),'git_blob':G.hexdigest()})
assert [x['git_blob'] for x in selected]==['1d71eb1937c09bbb698499dfa83dc5cdd5900c7d','a7fa18115acdb60eb49cd24ca18c66b7f6222b4d','87db9c4cfbbb0066ea995b6143156d6e6254ad231']
report={'status':'EXACT_5116_RUNTIME_ENTRIES_RESTORED','root':str(D),'entries':len(seen),'files':4648,'directories':456,'symlinks':12,'selected':selected,'elapsed':time.monotonic()-beg,'proof_calls':0,'provider_compiles':0}
(B/'RESTORATION.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
