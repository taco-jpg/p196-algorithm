from pathlib import Path
import json,hashlib,gzip
w=Path('/workspace/scratch/494839441414/cp99_root');out=w/'checkpoint113';out.mkdir(exist_ok=True)
names=['Terminal22N12GoodElevenTrees','Terminal22N12GoodElevenSeed']+[f'Terminal22N12GoodElevenStep{i}' for i in range(22,31)]+['Terminal31N12GoodLateTrees']+[f'Terminal31N12GoodLateStep{i}' for i in range(31,36)]+['Terminal20TwelveDeepPhase31Profile','Terminal20TwelvePhase36Sixth']
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
files=[];modules=[];runners=set()
def add(p,rel,binary=False):
 d=dict(local=str(p),path=rel,binary=binary,**pin(p.read_bytes()));files.append(d);return d
for n in names:
 source=w/'src/P196/W20ScalarT240'/f'{n}.lean';src=add(source,'working/'+n+'.lean.txt')
 runs=[]
 for p in sorted(w.glob(n+'.attempt*.run.json')):
  r=json.loads(p.read_text());runs.append(r);add(p,'diagnostics/'+p.name);add(Path(r['log']),'diagnostics/'+Path(r['log']).name);runners.add(Path(r['runner_snapshot']))
 assert runs and runs[-1]['exit_code']==0,(n,'latest not passed')
 assert src['sha256']==runs[-1]['actual_source_sha256'],n
 obj=w/'lib/lean/P196/W20ScalarT240'/f'{n}.olean';raw=obj.read_bytes();rawpin=pin(raw)
 dest=out/'original-objects'/f'{n}.olean.gz';dest.parent.mkdir(exist_ok=True);dest.write_bytes(gzip.compress(raw,compresslevel=6,mtime=0));stored=add(dest,'original-objects/'+dest.name,True)
 assert gzip.decompress(dest.read_bytes())==raw
 for p in sorted(w.glob(n+'.*source.lean.txt')):add(p,'failed-and-precompile/'+p.name)
 modules.append({'module':n,'source':src,'original_object':dict(local=str(obj),storage='exact original compressed with gzip; raw Git identity does not imply standalone raw Git availability',raw=rawpin,gzip=stored),'attempts':runs,'latest_status':'LOCAL_PASS','canonical_acceptance':False})
for p in sorted(runners):add(p,'runners/'+p.name)
for name in ['generate_good_eleven_prefix31.py','N12_GOOD_ELEVEN_PHASE31_ORIGIN.json','generate_good_late_phase36.py','N12_GOOD_LATE_PHASE36_ORIGIN.json','N12_GOOD_ELEVEN_NAMESPACE_REPAIR.json','N12_GOOD_ELEVEN_NAMESPACE_REPAIR2.json','N12_PHASE36_AUXILIARY_BOUND_CORRECTION.json','CP112_PUBLICATION_RECEIPT.json']:
 p=w/name;add(p,'evidence/'+name)
cap={'schema':'P196_CP113_ROOT_CAPTURE_V1','modules':modules,'files':files,'successful_dependencies_recompiled':0,'successful_dependencies_replayed':0,'saved_probe_reruns':0,'all19_original_objects_preserved':True}
p=out/'ROOT_CAPTURE.json';p.write_text(json.dumps(cap,indent=2)+'\n');print(json.dumps({'file':str(p),'module_count':len(modules),'file_count':len(files),'raw_object_bytes':sum(m['original_object']['raw']['bytes'] for m in modules),'gzip_bytes':sum(m['original_object']['gzip']['bytes'] for m in modules)}))
