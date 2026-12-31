from pathlib import Path
import json,hashlib,shutil,base64,zlib
P=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root103-six-fourteen-fifteen-boundary-name-retry-v2')
R=W/'stage';C=json.loads((W/'controls/config.json').read_bytes());reg=json.loads((R/'accepted.json').read_bytes())
core='P196.Direct196Overflow.BSixFourteenFifteenBoundary';thin='P196.Direct196Overflow.BThirteenNineElevenBoundary'
assert set(reg)=={core} and not (R/'completion.json').exists()
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(r):return {k:r.get(k,r.get('blob')) for k in ['bytes','sha256','git_blob']}
def copy(src,dest):
 p=P/dest;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p);return pin(p)
out=json.loads(Path(reg[core]['outcome']).read_bytes());assert out['status']=='SCOPED_RESEARCH_ACCEPTANCE' and out['all_actions']==4
assert out['full_theorem_assertions']==5 and out['definition_signatures']==2 and out['axiom_endpoint_count']==7
assert all(set(v)<=set(C['allowed_axioms']) for v in out['axioms'].values())
assert norm(out['source'])==norm(C['targets'][0]['source']) and norm(out['audit'])==norm(C['targets'][0]['audit'])
assert out['axioms']==reg[core]['axioms']
for kind in ['source','audit','object']:assert norm(out[kind])==norm(reg[core][kind])==norm(pin(Path(out[kind]['path'])))
for a in out['actions']:
 assert a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout']
 assert a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1'
 assert hashlib.sha256(Path(a['log']).read_bytes()).hexdigest()==a['log_sha256']
 assert json.loads((Path(out['actions'][0]['log']).parent/(a['name']+'.json')).read_bytes())==a
failed=R/'attempts/BThirteenNineElevenBoundary/attempt01';failure=json.loads((failed/'outcome.json').read_bytes())
assert failure['status']=='FAILED_PRESERVED' and len(failure['actions'])==1 and failure['actions'][0]['exit_code']==1
for rel in ['controls/config.json','controls/manifest.json','controls/run_boundary.py','controls/common.py','input/providers.json']:
 copy(W/rel,'control_references/'+rel)
copy(R/'accepted.json','accepted.json')
for module in [core,thin]:
 p=R/'attempts'/module.rsplit('.',1)[1]/'attempt01'
 for f in p.iterdir():
  if f.is_file():copy(f,'attempts/'+module.rsplit('.',1)[1]+'/attempt01/'+f.name)
raw=Path(out['object']['path']).read_bytes();encoded=base64.b64encode(zlib.compress(raw,9))+b'\n';carrier=P/'objects/BSixFourteenFifteenBoundary.olean.zlib.b64';carrier.parent.mkdir(parents=True,exist_ok=True);carrier.write_bytes(encoded)
assert zlib.decompress(base64.b64decode(encoded))==raw
capture=dict(schema='p196.root104.boundary-core.partial-context-capture.v1',status='CORE_FOUR_GATE_ACCEPTANCE_THIN_STRICT_FAILED',accepted_modules=[core],unaccepted_modules=[thin],original_registry=pin(R/'accepted.json'),core_outcome=pin(Path(reg[core]['outcome'])),core_object=out['object'],raw_object_git_is_logical=True,core_object_carrier=pin(carrier),full_theorem_assertions=5,predicate_bodies=2,successful_required_actions=4,whole_context_completion_exists=False,completion_imputed=False,thin_failure=pin(failed/'outcome.json'),core_replays_by_capture=0,native_actions_by_capture=0,qualification='The first target passed all four required actions before the second target strict failure. Preserve the original partial registry and all original actions. There is no completed two-target scope receipt; none is manufactured.')
(P/'capture.json').write_text(json.dumps(capture,indent=2)+'\n')
rows=[]
for f in sorted(P.rglob('*')):
 if f.is_file() and f.name not in ['publication_rows.json','path_map.json']:
  q=pin(f);q['relative_path']=str(f.relative_to(P));q['characters']=len(f.read_text());rows.append(q)
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n');print(json.dumps(dict(paths=len(rows),bytes=sum(x['bytes'] for x in rows),carrier=pin(carrier))))
