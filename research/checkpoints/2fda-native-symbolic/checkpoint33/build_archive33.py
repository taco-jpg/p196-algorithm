from pathlib import Path
import hashlib,json,stat,zipfile
R=Path('/workspace/scratch/2fda1e9ac317/restored_after_native05/root_checkpoint33');P='research/checkpoints/2fda-native-symbolic/'
D=json.loads((R/'PUBLISH_INPUTS_PINNED.json').read_bytes());F={}
def add(n,p):
 p=Path(p);assert p.is_file(),p
 if n in F:assert F[n].read_bytes()==p.read_bytes()
 else:F[n]=p
for e in D['entries']:
 if not e.get('local_path'):continue
 n=e['path'][len(P):]
 add(n if n.startswith('checkpoint33/') else 'checkpoint33/'+n,e['local_path'])
A=R.parent/'root_hosted_continuation02/accepted/ready'
for p in A.rglob('*'):
 if p.is_file():add('checkpoint33/accepted/continuation02_ready/original/'+p.relative_to(A).as_posix(),p)
for n in ['CHECKPOINT33_PUBLICATION.json','PUBLISH_INPUTS_PINNED.json','build_checkpoint33.py','build_archive33.py']:
 add('checkpoint33/'+n,R/n)
reg=json.loads((R/'ACCEPTED_PAIR_REGISTRY_LIVE.json').read_bytes());wanted={x['module']:x for x in reg['pairs']}
for pair in json.loads((A/'ROOT_ACCEPTANCE.json').read_bytes())['accepted_pairs']:
 for k in ['source','object']:
  b=Path(pair[k+'_path']).read_bytes();assert hashlib.sha256(b).hexdigest()==wanted[pair['module']][k+'_sha256']
manifest={'schema':'p196.neutral9.checkpoint33.archive.v1','publication':json.loads((R/'CHECKPOINT33_PUBLICATION.json').read_bytes()),'previous_checkpoint_library':'libfile_e871f9fcc7648191a4f0b83c447602f4','required_base299_library':'libfile_4117feb0351881919cc8377c8cdc0f56','scope':'Accepted310 snapshot, one newly accepted original pair with stage evidence, exact299-to310 delta,52 frozen pending sources, all new source reviews and preserved activation controls. Original03 root acceptances are not included.','files':{}}
for n,p in sorted(F.items()):
 b=p.read_bytes();manifest['files'][n]={'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'mode':stat.S_IMODE(p.stat().st_mode)}
O=Path('/dev/shm/p196_checkpoint33_archive');O.mkdir(exist_ok=True);zpath=O/'P196_Neutral9_Checkpoint33_Increment.zip';assert not zpath.exists()
with zipfile.ZipFile(zpath,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for n,p in sorted(F.items()):
  b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==manifest['files'][n]['sha256'];z.write(p,n)
 z.writestr('CHECKPOINT33_ARCHIVE_MANIFEST.json',json.dumps(manifest,sort_keys=True,indent=2)+'\n')
with zipfile.ZipFile(zpath) as z:assert z.testzip() is None and len(z.namelist())==len(F)+1
b=zpath.read_bytes();d={'filename':zpath.name,'path':str(zpath),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'members':len(F)+1}
(R/'CHECKPOINT33_ARCHIVE_PREUPLOAD.json').write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d))
