from pathlib import Path
import base64,gzip,hashlib,json
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root97-thirteen-zero-two-native-retry-v2')
C=Path('/workspace/library-files/p196-root95-coordination-5c8c105226cc')
M='P196.Direct196Overflow.BThirteenZeroTwoExclusion'
O=W/'stage/attempts/BThirteenZeroTwoExclusion/attempt01'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def exact(p,row):assert dig(p.read_bytes())=={k:row[k] for k in ('bytes','sha256','git_blob')},str(p)
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():assert p.read_bytes()==b,str(p)
    else:p.write_bytes(b)
def save(p,obj):put(p,(json.dumps(obj,indent=2)+'\n').encode())
o=json.loads((O/'outcome.json').read_bytes())
a=json.loads((W/'stage/accepted.json').read_bytes())
c=json.loads((W/'stage/completion.json').read_bytes())
cfg=json.loads((W/'controls/config.json').read_bytes())
manifest=json.loads((W/'controls/manifest.json').read_bytes())
assert o['status']==c['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4
assert o['module']==M and set(a)=={M} and c['targets']==[M] and c['successful_proof_actions']==4
assert (o['full_theorem_assertions'],o['definition_signatures'],o['axiom_endpoint_count'])==(3,0,3)
assert (c['full_theorem_assertions'],c['definition_signatures'],c['definition_body_assertions'],c['axiom_endpoint_count'])==(3,0,0,3)
assert (o['historical_provider_count'],o['additional_historical_provider_count'],o['retained_native_provider_count'],o['active_provider_count'])==(84,42,1,127)
for e in manifest['files']:exact(W/e['relative_path'],e)
exact(W/'controls/manifest.json',o['control_manifest'])
assert c['control_manifest']==o['control_manifest']
exact(W/'stage/accepted.json',c['accepted_registry'])
for kind in ('source','audit','object'):
    assert o[kind]==a[M][kind]
    exact(Path(o[kind]['path']),o[kind])
assert (O/'selected_source.lean').read_bytes()==Path(o['source']['path']).read_bytes()
assert (O/'selected_audit.lean').read_bytes()==Path(o['audit']['path']).read_bytes()
assert [x['name'] for x in o['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
for action in o['actions']:
    assert action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False
    assert action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1'
    assert json.loads((O/(action['name']+'.json')).read_bytes())==action
    assert hashlib.sha256((O/(action['name']+'.log')).read_bytes()).hexdigest()==action['log_sha256']
assert o['actions'][0]['command'][-2]==o['object']['path'] and o['actions'][1]['command'][-1]==M
assert o['axioms']==a[M]['axioms'] and set(o['axioms'])==set(o['endpoints'])==set(cfg['targets'][0]['endpoints'])
assert all(set(x)<=set(cfg['allowed_axioms']) for x in o['axioms'].values())
assert o['accepted_dependency_compilation'] is False and o['accepted_dependency_replay'] is False and o['old_intake_actions']==0
assert c['accepted_dependency_compilations']==c['accepted_dependency_replays']==0 and c['p196_status']==o['p196_status']=='UNDECIDED'
raw=Path(o['object']['path']).read_bytes()
assert dig(raw)==dict(bytes=396112,sha256='1b72786bec1647ca19394704e0ef64f8a868792012d6714d7ed0539786ffb248',git_blob='f2c4f3324c7ff9c60509e7d282798e1869b00328')
compressed=gzip.compress(raw,compresslevel=9,mtime=0)
carrier=dict(schema='p196.exact-accepted-object.gzip-base64.v1',module=M,raw_object=o['object'],acceptance_outcome=pin(O/'outcome.json'),encoding='gzip+base64',gzip_bytes=len(compressed),gzip_sha256=hashlib.sha256(compressed).hexdigest(),data=base64.b64encode(compressed).decode())
carrier_path=W/'object_export/compact_carrier.json';save(carrier_path,carrier)
decoded=gzip.decompress(base64.b64decode(json.loads(carrier_path.read_bytes())['data'],validate=True));assert decoded==raw
payloads=[pin(p) for p in sorted(O.iterdir()) if p.is_file()]+[pin(W/'stage/accepted.json'),pin(W/'stage/completion.json'),pin(carrier_path)]
save(C/'1302_acceptance_rows.json',payloads)
capture=dict(schema='p196.thirteen-zero-two.acceptance-capture.v1',status='ACTUAL_FOUR_GATE_ACCEPTANCE_CAPTURED',module=M,control_root=str(W),payloads=payloads,outcome=pin(O/'outcome.json'),registry=pin(W/'stage/accepted.json'),completion=pin(W/'stage/completion.json'),carrier=pin(carrier_path),raw_object=o['object'],config=pin(W/'controls/config.json'),manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_thirteen_zero_two.py'),whole_peer_map='a6ac6e72fcb6be2f750c97d7fcefc4383254d82c',delta_peer_map='96ed9445b61b1f36f8b9b255bfc8d1e17b72b53a',full_theorem_assertions=3,definition_signatures=0,definition_body_assertions=0,successful_actions=4,required_provider_count=127,graph_nodes=128,native_actions_by_exporter=0,accepted_provider_rebuilds=0,accepted_provider_replays=0,raw_object_decode_roundtrip=True,physical_publication_status='PENDING',historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,p196_status='UNDECIDED')
save(C/'1302_acceptance_capture.json',capture)
print(json.dumps({k:v for k,v in capture.items() if k!='payloads'},indent=2))
