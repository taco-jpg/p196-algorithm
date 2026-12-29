from pathlib import Path
import hashlib,gzip,tarfile,subprocess,json,io
mods=Path('t14g6_stack3_modules.txt').read_text().splitlines()
sha=lambda b:hashlib.sha256(b).hexdigest()
base=json.loads(Path('t14g6-stack3-custody-manifest.json').read_text())
manifest={'lean':'4.19.0','base_custody_commit':'b664fa43a1fad9f034cdd1a597eaa2650a27844a','base_manifest_git_blob':'72aec19ca1baaedad1a9b3059bc9ad08b8aaee48','scope':'Exact original Class3 stack-cycle proof of single remaining obligation (seed34 phase6); repaired replay partitions override only listed original modules, all untouched original byte identities remain those of the base custody manifest. No actual return or actual196/global all-N claim.','current_modules':{},'delta_archives':{},'replay_failures':[{'source':'Class3Stack3Group14Edge12.failed.replay.lean','original_module':'Class3Stack3Group14Edge12','original_custody':'b664fa43a1fad9f034cdd1a597eaa2650a27844a','exit':137,'accepted':False,'repair':'four independently checked single-edge/root/bound modules and aggregation with same API'},{'source':'Class3Stack5Group4.failed.replay.lean','original_module':'Class3Stack5Group4','original_custody':'b664fa43a1fad9f034cdd1a597eaa2650a27844a','exit':137,'accepted':False,'repair':'140 deduplicated tiny forward-edge gates; exact trace reassembly, no monolith rerun'}]}
groups=[];cur=[];wt=0;endpoint=0;receipts=[]
for m in mods:
 src=Path(m+'.lean').read_bytes();raw=Path(m+'.olean').read_bytes();gz=subprocess.check_output(['gzip','-n','-c',m+'.olean']);assert gzip.decompress(gz)==raw
 c=Path(m+'.compile.txt').read_text();assert 'sorryAx' not in c and 'error:' not in c
 endpoint+=sum('axioms'in l for l in c.splitlines())
 old=base['modules'].get(m)
 info={'source_sha256':sha(src),'source_bytes':len(src),'raw_olean_sha256':sha(raw),'raw_bytes':len(raw),'gzip_sha256':sha(gz),'gzip_bytes':len(gz),'compile_exit':0}
 if old and all(old[z]==info[z] for z in ('source_sha256','raw_olean_sha256','gzip_sha256')):
  info['archive']=old['archive'];info['custody']='base'
 else:
  Path(m+'.olean.gz').write_bytes(gz)
  info['custody']='delta'
  w=(len(src)+511)//512*512+(len(gz)+511)//512*512+1024
  if cur and wt+w>280000:groups.append(cur);cur=[];wt=0
  cur.append(m);wt+=w
 manifest['current_modules'][m]=info
 receipts.append(f'=== {m}: strict compile exit0 ===\n'+c)
if cur:groups.append(cur)
for i,group in enumerate(groups):
 name=f't14g6-stack3-repair-{i:02}.tar'
 with tarfile.open(name,'w',format=tarfile.USTAR_FORMAT) as tf:
  for m in group:
   for ext in ('.lean','.olean.gz'):
    b=Path(m+ext).read_bytes();ti=tarfile.TarInfo(m+ext);ti.size=len(b);ti.mode=0o644;ti.mtime=0;tf.addfile(ti,io.BytesIO(b))
   manifest['current_modules'][m]['archive']=name
 with tarfile.open(name) as tf:
  for m in group:
   for ext in ('.lean','.olean.gz'):assert tf.extractfile(m+ext).read()==Path(m+ext).read_bytes()
 raw=Path(name).read_bytes();manifest['delta_archives'][name]={'bytes':len(raw),'sha256':sha(raw)}
 if len(raw)>350000:
  parts=[]
  for j in range(0,len(raw),300000):
   b=raw[j:j+300000];fn=f'{name}.part{j//300000:02}';Path(fn).write_bytes(b);parts.append({'name':fn,'bytes':len(b),'sha256':sha(b)})
  assert b''.join(Path(p['name']).read_bytes() for p in parts)==raw
  manifest['delta_archives'][name]['transport_fragments']=parts
manifest['printed_endpoint_count']=endpoint
Path('t14g6-stack3-final-compile-receipts.txt').write_text('\n'.join(receipts))
# This manifest does not claim replay completion; the separate final receipt records that status.
Path('t14g6-stack3-final-custody.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('modules',len(mods),'endpoints',endpoint,'delta',sum(x['custody']=='delta' for x in manifest['current_modules'].values()),'archives',len(groups),'bytes',sum(a['bytes'] for a in manifest['delta_archives'].values()))
