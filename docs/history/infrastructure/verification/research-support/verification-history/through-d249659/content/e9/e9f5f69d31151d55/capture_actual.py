from pathlib import Path
import base64,hashlib,json,zlib
X=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root128-saturated687-native-retry-v4')
A=W/'stage/attempts/BSixEightSevenFifteenHistory/attempt01'
MODULE='P196.Direct196Overflow.BSixEightSevenFifteenHistory'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def copy(p,rel):write(X/rel,p.read_bytes())
C=json.loads((W/'controls/config.json').read_bytes());T=C['targets'][0]
M=json.loads((W/'controls/manifest.json').read_bytes())
assert pin((W/'controls/manifest.json').read_bytes())['sha256']=='c9a1e8d84368e093bbf3b8913deca79aaad2c6338048781399009cff7cbb9f29'
for p in M['files']:assert pin((W/p['relative_path']).read_bytes())==norm(p),p
O=json.loads((A/'outcome.json').read_bytes());R=json.loads((W/'stage/accepted.json').read_bytes())
assert C['fixed_order']==[MODULE] and len(C['targets'])==1 and set(R)=={MODULE}
assert O['status']=='SCOPED_RESEARCH_ACCEPTANCE' and O['module']==MODULE and O['all_actions']==4
assert O['source']['git_blob']=='448d501ec0d1a5c5c94e9647368323794e7eeb28'
assert O['audit']['git_blob']=='c67cfc875ffbd0c3171ac14a61495921685432da'
for k in ('source','audit','object'):
 assert O[k]==R[MODULE][k]
 if k!='object':assert norm(O[k])==norm(T[k])
assert O['endpoints']==T['endpoints'] and O['full_theorem_assertions']==O['definition_signatures']==1 and O['axiom_endpoint_count']==2
assert O['accepted_dependency_compilation'] is False and O['accepted_dependency_replay'] is False
names=['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
assert [a['name'] for a in O['actions']]==names
for a in O['actions']:
 assert a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout']
 assert a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592
 assert a['cpu_affinity']==[7] and a['LEAN_NUM_THREADS']=='1'
 assert json.loads((A/(a['name']+'.json')).read_bytes())==a
 assert hashlib.sha256((A/(a['name']+'.log')).read_bytes()).hexdigest()==a['log_sha256']
assert all(O['axioms'][e]==[] for e in T['definition_endpoints'])
assert all(set(O['axioms'][e])<=set(C['allowed_axioms']) for e in T['theorem_endpoints'])
assert json.loads((X/'invocation/original_tool_return.json').read_bytes())['session_id']==56814
assert json.loads((X/'invocation/terminal_tool_return.json').read_bytes())['exit_code']==0
raw=Path(O['object']['path']).read_bytes();assert pin(raw)==norm(O['object'])
rawpath=X/'raw/BSixEightSevenFifteenHistory.olean';write(rawpath,raw)
for p in A.iterdir():
 if p.is_file():copy(p,'attempt/'+p.name)
for n in ('accepted.json','completion.json'):copy(W/'stage'/n,'batch/'+n)
for n in ('config.json','manifest.json','run_pair.py','common.py','reference_gate_utility.py'):copy(W/'controls'/n,'context/controls/'+n)
for label,path in [('source',T['source_path']),('audit',T['audit_path'])]:copy(W/path,label+'/'+Path(path).name)
for n in ('path_map.json','report.json'):
 p=X/'independent_controller_peer'/n;write(p,json.loads(Path(str(p)+'.wire.json').read_bytes())['content'].encode())
encoded=base64.b64encode(zlib.compress(raw,9)).decode();parts=[]
for i in range(0,len(encoded),160000):
 rel=f'object_carrier/part{i//160000+1:02d}.b64.txt';b=encoded[i:i+160000].encode();write(X/rel,b);parts.append(dict(relative_path=rel,**pin(b)))
assert zlib.decompress(base64.b64decode(''.join((X/p['relative_path']).read_text() for p in parts),validate=True))==raw
descriptor=dict(schema='p196.exact-original-olean.zlib-base64.v1',module=MODULE,original_session=56814,codec='base64(zlib(original_raw_bytes))',raw=norm(O['object']),parts=parts,decode_roundtrip='EXACT',raw_logical_git_not_claimed_as_physical_blob=True)
write(X/'object_carrier/descriptor.json',(json.dumps(descriptor,indent=2)+'\n').encode())
index=dict(schema='p196.saturated687.v4.actual-acceptance-index.v1',status='COMPLETE_ORIGINAL_FOUR_GATE_ACCEPTANCE',original_session=56814,exit_code=0,invocations=1,context=str(W),module=MODULE,source=O['source'],audit=O['audit'],object=O['object'],persistent_raw=str(rawpath),axioms=O['axioms'],full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1,successful_required_actions=4,actions=O['actions'],outcome=pin((A/'outcome.json').read_bytes()),registry=pin((W/'stage/accepted.json').read_bytes()),completion=pin((W/'stage/completion.json').read_bytes()),controls_capsule='b804b3254f9e4256dce6cb28c74a2e25eda5458d',controller_peer='89abc7bb3565ec617b14406f70784f4330375086',source_delta_peer='565e11a4daf98286c6c02e597d9620fe2ea7adeb',original18673_partial_evidence='b74ef021ebc87e7d7002aa3e61027f78de56b4f9',source_and_audit_unchanged_after_seal=True,accepted_provider_compilations=0,accepted_provider_replays=0,original8810='HOST_LOSS_UNKNOWN_UNCHANGED')
write(X/'acceptance_index.json',(json.dumps(index,indent=2)+'\n').encode())
paths=[p for p in X.rglob('*') if p.is_file() and 'raw' not in p.relative_to(X).parts and not p.name.endswith('.wire.json') and p.name not in ('publication_queue.json','remote_map.json','publication_receipt.json')]
queue=dict(schema='p196.saturated687.v4.evidence-publication-queue.v1',root=str(X),payloads=[dict(relative_path=str(p.relative_to(X)),**pin(p.read_bytes())) for p in sorted(paths)],raw_excluded_from_text_publication=norm(O['object']),raw_recoverable_through_exact_parts=True)
write(X/'publication_queue.json',(json.dumps(queue,indent=2)+'\n').encode())
print(json.dumps(dict(status=index['status'],payloads=len(queue['payloads']),unique=len({p['git_blob'] for p in queue['payloads']}),index=pin((X/'acceptance_index.json').read_bytes()),outcome=index['outcome'],registry=index['registry'],completion=index['completion'],object=norm(O['object']),carrier=pin((X/'object_carrier/descriptor.json').read_bytes()),publication_queue=str(X/'publication_queue.json')),indent=2))
