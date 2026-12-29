from pathlib import Path
import hashlib,gzip,tarfile,subprocess,json,io
mods=Path('t14g6_pair34_modules.txt').read_text().splitlines()
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest={'lean':'4.19.0','command':'lean -j1 -DwarningAsError=true -o M.olean M.lean; lean4checker M','prior_commit':'f517fd309a58c862ed67fa88c182afd651d44da1','scope':'Exact ORIGINAL all-width Class3 returning-left exclusion: shaped predecessor invariant, target palette and four local paired support rounds, actual seed34 outside. All original phase-preserving true time rotations excluded, T14/G6 remaining classes16,18 only. No actual196/Lychrel or all-N assertion.','modules':{},'archives':{}}
groups=[];cur=[];wt=0;endpoint=0;receipts=[]
for m in mods:
 src=Path(m+'.lean').read_bytes();raw=Path(m+'.olean').read_bytes();gz=subprocess.check_output(['gzip','-n','-c',m+'.olean']);assert gzip.decompress(gz)==raw
 Path(m+'.olean.gz').write_bytes(gz)
 c=Path(m+'.compile.txt').read_text();r=Path(m+'.replay.txt').read_text()
 assert 'sorryAx' not in c and 'error:' not in c and 'error:' not in r
 endpoint+=sum('axioms' in l for l in c.splitlines())
 manifest['modules'][m]={'source_sha256':sha(src),'source_bytes':len(src),'raw_olean_sha256':sha(raw),'raw_bytes':len(raw),'gzip_sha256':sha(gz),'gzip_bytes':len(gz),'compile_exit':0,'same_object_checker_exit':0,'replay_log_sha256':sha(r.encode())}
 receipts.append(f'=== {m}: strict compile exit0 ===\n'+c+f'=== {m}: official same-object replay exit0 ===\n'+r)
 w=(len(src)+511)//512*512+(len(gz)+511)//512*512+1024
 if cur and wt+w>280000:groups.append(cur);cur=[];wt=0
 cur.append(m);wt+=w
if cur:groups.append(cur)
for i,group in enumerate(groups):
 name=f't14g6-pair34-bundle-{i:02}.tar'
 with tarfile.open(name,'w',format=tarfile.USTAR_FORMAT) as tf:
  for m in group:
   for ext in ('.lean','.olean.gz'):
    b=Path(m+ext).read_bytes();ti=tarfile.TarInfo(m+ext);ti.size=len(b);ti.mode=0o644;ti.mtime=0;tf.addfile(ti,io.BytesIO(b))
   manifest['modules'][m]['archive']=name
 with tarfile.open(name) as tf:
  for m in group:
   for ext in ('.lean','.olean.gz'):
    assert tf.extractfile(m+ext).read()==Path(m+ext).read_bytes()
 raw=Path(name).read_bytes();manifest['archives'][name]={'bytes':len(raw),'sha256':sha(raw)}
 if len(raw)>350000:
  parts=[]
  for j in range(0,len(raw),300000):
   b=raw[j:j+300000];fn=f'{name}.part{j//300000:02}';Path(fn).write_bytes(b);parts.append({'name':fn,'bytes':len(b),'sha256':sha(b)})
  assert b''.join(Path(p['name']).read_bytes() for p in parts)==raw
  manifest['archives'][name]['transport_fragments']=parts
manifest['printed_endpoint_count']=endpoint
manifest['official_replay_completed']=True
Path('t14g6-pair34-receipts.txt').write_text('\n'.join(receipts))
Path('t14g6-pair34-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('modules',len(mods),'endpoints',endpoint,'archives',len(groups),'bytes',sum(a['bytes'] for a in manifest['archives'].values()))
