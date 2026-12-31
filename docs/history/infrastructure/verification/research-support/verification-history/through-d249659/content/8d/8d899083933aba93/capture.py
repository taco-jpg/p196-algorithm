from pathlib import Path
import json,hashlib,shutil,base64,zlib
P=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root104-thirteen-nine-eleven-boundary-clock-native-v1')
R=W/'stage';C=json.loads((W/'controls/config.json').read_bytes())
name='P196.Direct196Overflow.BThirteenNineElevenBoundary'
reg=json.loads((R/'accepted.json').read_bytes());done=json.loads((R/'completion.json').read_bytes())
assert set(reg)=={name} and done['targets']==[name] and done['status']=='SCOPED_RESEARCH_ACCEPTANCE'
assert done['full_theorem_assertions']==2 and done['definition_signatures']==done['definition_body_assertions']==1 and done['successful_proof_actions']==4
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(x):return {k:x[k] for k in ['bytes','sha256','git_blob']}
def cp(src,dest):
 p=P/dest;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
outpath=Path(reg[name]['outcome']);out=json.loads(outpath.read_bytes())
assert out['status']=='SCOPED_RESEARCH_ACCEPTANCE' and out['all_actions']==4
assert out['full_theorem_assertions']==2 and out['definition_signatures']==1 and out['axiom_endpoint_count']==3
assert out['axioms']==reg[name]['axioms'] and all(set(v)<=set(C['allowed_axioms']) for v in out['axioms'].values())
assert norm(out['source'])==norm(C['targets'][0]['source']) and norm(out['audit'])==norm(C['targets'][0]['audit'])
for k in ['source','audit','object']:assert norm(out[k])==norm(reg[name][k])==norm(pin(Path(out[k]['path'])))
assert [a['name'] for a in out['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
for a in out['actions']:
 assert a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout']
 assert a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1'
 assert hashlib.sha256(Path(a['log']).read_bytes()).hexdigest()==a['log_sha256']
 assert json.loads((outpath.parent/(a['name']+'.json')).read_bytes())==a
for f in outpath.parent.iterdir():
 if f.is_file():cp(f,'attempt/'+f.name)
for n in ['accepted.json','completion.json']:cp(R/n,n)
for n in ['controls/config.json','controls/manifest.json','controls/run_thin.py','controls/common.py','input/providers.json']:
 cp(W/n,'control_references/'+n)
raw=Path(out['object']['path']).read_bytes();encoded=base64.b64encode(zlib.compress(raw,9))+b'\n'
carrier=P/'objects/BThirteenNineElevenBoundary.olean.zlib.b64';carrier.parent.mkdir(parents=True,exist_ok=True);carrier.write_bytes(encoded)
assert zlib.decompress(base64.b64decode(encoded))==raw
old=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root103-six-fourteen-fifteen-boundary-name-retry-v2')
assert not (old/'stage/completion.json').exists()
cap=dict(schema='p196.root105.thin-boundary.acceptance-capture.v1',status='THIN_ONLY_FOUR_GATE_ACCEPTANCE',module=name,outcome=pin(outpath),accepted_registry=pin(R/'accepted.json'),fresh_thin_completion=pin(R/'completion.json'),raw_object=out['object'],raw_object_git_is_logical=True,raw_carrier=pin(carrier),source=out['source'],audit=out['audit'],full_theorem_assertions=2,complete_predicates=1,successful_required_actions=4,core_provider_replayed=False,core_provider_recompiled=False,old_partial_context_completion_imputed=False,native_actions_by_capture=0,qualification='The fresh context accepts only the thin wrapper. Its core provider was already independently accepted in the earlier partially failed context. The old context remains partial; the new completion covers only the thin target.')
(P/'capture.json').write_text(json.dumps(cap,indent=2)+'\n')
rows=[]
for f in sorted(P.rglob('*')):
 if f.is_file() and f.name not in ['publication_rows.json','remote_publication.json']:
  rows.append(pin(f)|dict(relative_path=str(f.relative_to(P)),characters=len(f.read_text())))
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(dict(paths=len(rows),bytes=sum(x['bytes'] for x in rows),outcome=pin(outpath),registry=pin(R/'accepted.json'),completion=pin(R/'completion.json'),carrier=pin(carrier))))
