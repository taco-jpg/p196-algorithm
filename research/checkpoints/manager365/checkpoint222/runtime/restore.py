from pathlib import Path
import hashlib,json,os,shutil,stat,time
B=Path(__file__).parent
cfg=json.loads((B/'PLAN.json').read_text())
raw=Path(cfg['manifest']).read_bytes()
assert hashlib.sha256(raw).hexdigest()==cfg['manifest_sha256']
manifest=json.loads(raw); donor=Path(cfg['donor']); target=Path(cfg['destination'])
def ident(p):
 h=hashlib.sha256(); n=0
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1<<20),b''): h.update(b); n+=len(b)
 return {'bytes':n,'sha256':h.hexdigest()}
def equal(p,e): return ident(p)=={k:e[k] for k in ('bytes','sha256')}
t=time.monotonic(); plan=[]; seen=set()
for e in manifest:
 p=e['path']; assert not Path(p).is_absolute() and '..' not in Path(p).parts
 if e['kind']=='file':
  src=donor/p; dst=target/p; assert equal(src,e),str(src)
  plan.append((src,dst,{k:e[k] for k in ('bytes','sha256')},e['mode']))
for e in cfg['external']:
 rel=Path(e['original']).relative_to(cfg['original_alias']); src=donor/rel; dst=Path(e['relocated'])
 assert str(dst).startswith(('/tmp/p196-manager769-runtime-data217/','/dev/shm/p196-manager769-runtime-data218/'))
 assert equal(src,e['identity']),str(src)
 assert str(dst) not in seen; seen.add(str(dst))
 plan.append((src,dst,{k:e['identity'][k] for k in ('bytes','sha256')},stat.S_IMODE(src.stat().st_mode)))
print(json.dumps({'source_payloads_verified':len(plan),'bytes':sum(e['bytes'] for _,_,e,_ in plan)}),flush=True)
for e in manifest:
 if e['kind']=='directory':
  p=target/e['path'];p.mkdir(parents=True,exist_ok=True);os.chmod(p,e['mode'])
records=[]
for src,dst,e,mode in plan:
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists(): assert not dst.is_symlink() and equal(dst,e),str(dst)
 else:
  with src.open('rb') as fi, dst.open('xb') as fo:
   shutil.copyfileobj(fi,fo,1<<20);fo.flush();os.fsync(fo.fileno())
  os.chmod(dst,mode)
 assert equal(dst,e) and stat.S_IMODE(dst.stat().st_mode)==mode,str(dst)
 records.append({'source':str(src),'destination':str(dst),'identity':e,'mode':mode})
for e in manifest:
 p=target/e['path']
 if e['kind']=='symlink':
  if p.is_symlink(): assert os.readlink(p)==e['target'],str(p)
  else:
   assert not p.exists(),str(p);p.parent.mkdir(parents=True,exist_ok=True);p.symlink_to(e['target'])
for e in manifest:
 p=target/e['path'];assert stat.S_IMODE(p.lstat().st_mode)==e['mode'],str(p)
 if e['kind']=='file':assert equal(p,e),str(p)
 elif e['kind']=='symlink':assert p.is_symlink() and os.readlink(p)==e['target'] and p.exists(),str(p)
 else:assert p.is_dir() and not p.is_symlink(),str(p)
alias=Path(cfg['original_alias']);assert alias.is_symlink() and alias.resolve()==target
receipt={'schema':'p196-runtime-exact-byte-restore-actual222','status':'PASS','donor_read_only':str(donor),'destination':str(target),'manifest_entries':len(manifest),'payloads':len(records),'payload_bytes':sum(x['identity']['bytes'] for x in records),'records':records,'original_alias':str(alias),'original_alias_preserved':True,'native_calls':0,'provider_rebuilds':0,'foreign_mutations':0,'elapsed_seconds':time.monotonic()-t,'device':target.stat().st_dev,'free_bytes':shutil.disk_usage(target).free}
(B/'ACTUAL.json').write_text(json.dumps(receipt,indent=2)+'\n')
summary={k:v for k,v in receipt.items() if k!='records'}
(B/'RECEIPT.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary),flush=True)
