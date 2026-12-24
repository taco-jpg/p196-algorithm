"""Copy the validated intake into an inactive packet; no proof, Git, or network action."""
from pathlib import Path
import hashlib, json
R=Path('/workspace/scratch/76779bbf1a69'); W=R/'ci_prepared/continuation_51650321813'; P=W/'packet'
O=R/'ci_prepared/packet'; I=R/'ci_runs/run51650321813/continuation_intake'
C='research/ci/serotine5_rank_certificate'; F='.github/workflows/research-serotine5-rank-certificate.yml'
N='P196.UniformSixRelaxationProbe.StationaryTripleRankCore'
S='f228f620cfc5f4bbd93e1610533adf961e9368e4fbde3c9ac864f2fcb70d40d4'; B='129897e83b22446c54efac1004126cdcf9788bed'
BASE='b276a9ea471cfae85b3a6e66a95caa18d04d6596'; OLD='9c307c90f3f7570f061b6c8caf1457aed0a4c71a9a120a06ca87799bdbbc1b9e'
def pin(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(p,b): p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(b)
assert not W.exists(), 'Preserve earlier assembly'
o=json.loads((R/'ci_prepared/publication_files.json').read_text()); m=json.loads((I/'publication_manifest.json').read_text()); raw=(I/'continuation.proposed.json').read_bytes()
assert pin(raw)==m['files']['continuation.proposed.json']; a=json.loads(raw)
assert (len(a['accepted_modules']),len(a['targets']),len(a['input_files']),len(m['overlay_files']))==(56,200,739,467)
W.mkdir()
for x in o['files']:
 b=(O/x['path']).read_bytes(); assert pin(b)=={'bytes':x['bytes'],'sha256':x['sha256'],'git_blob':x['sha']}; put(P/x['path'],b)
for p,x in m['overlay_files'].items():
 b=(I/'packet_overlay'/p).read_bytes(); assert pin(b)==x and not (P/p).exists(); put(P/p,b)
p=a['targets'][N]['source_file']; b=(R/'ci_prepared/diagnostics/run_51650321813/StationaryTripleRankCore.lean.txt').read_bytes()
assert pin(b)=={'bytes':1567,'sha256':S,'git_blob':B}; put(P/p,b)
a['targets'][N].update(source_sha256=S,source_git_blob=B); a['input_files'][p]=pin(b); a['base_commit']=BASE; a['status']='PREPARED_NOT_EXECUTED'
raw=(json.dumps(a,indent=2)+'\n').encode(); put(P/C/'source_pins.json',raw)
w=(O/F).read_bytes(); needle=('PINS_SHA256: '+OLD).encode(); assert w.count(needle)==1
w=w.replace(needle,('PINS_SHA256: '+pin(raw)['sha256']).encode(),1); put(P/F,w)
files=[]
for p in sorted(list(a['input_files'])+[C+'/controller.py',C+'/source_pins.json',F]):
 x=pin((P/p).read_bytes())
 if p in a['input_files']: assert x==a['input_files'][p],p
 files.append({'path':p,'mode':'100644','type':'blob','sha':x['git_blob'],'sha256':x['sha256'],'bytes':x['bytes']})
old={x['path']:x for x in o['files']}; changed=[x['path'] for x in files if x['path'] in old and x['sha']!=old[x['path']]['sha']]
assert set(changed)=={a['targets'][N]['source_file'],C+'/source_pins.json',F}
r={'schema':'p196-continuation-publication-files-v1','parent_commit':BASE,'parent_tree':'12106654491ef0f82bfce19c62247560fc983e31','branch':a['branch'],'status':'PREPARED_NOT_EXECUTED','accepted_imports':56,'pending_targets':200,'pending_audit_endpoints':sum(len(x['endpoints']) for x in a['targets'].values()),'controller_sha256':a['controller_sha256'],'utility_sha256':a['utility_sha256'],'pins_sha256':pin(raw)['sha256'],'workflow_sha256':pin(w)['sha256'],'changed_existing_packet_paths':changed,'added_validated_intake_files':467,'files':files,'compiler_invocations':0,'checker_invocations':0,'reference_updates':0}
put(W/'publication_files.json',(json.dumps(r,indent=2)+'\n').encode())
t=[{k:x[k] for k in ('path','mode','type','sha')} for x in files]; put(W/'packet_tree_entries.json',(json.dumps(t,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in r.items() if k!='files'},indent=2))
