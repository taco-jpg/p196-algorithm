from pathlib import Path
import ast,copy,difflib,hashlib,json,os,shutil,stat
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
O=B/'root107-six-two-one-ram-native-retry-v2';W=B/'root107-six-two-one-normalized-ram-retry-v3'
R=Path('/dev/shm/p196-5c8c-root107-621-ram-v3');OR=Path('/dev/shm/p196-5c8c-root107-621-ram-v2')
S=Path('/workspace/library-files/p196-root107-six-two-one-native-repair-5c8c105226cc')
Q=Path('/workspace/library-files/p196-root107-621-normalization-review-5c8c105226cc')
D=Path('/workspace/library-files/p196-root95-coordination-5c8c105226cc')
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def rec(p,rel=None):return dict(relative_path=rel or str(p.relative_to(W)),**dig(p.read_bytes()))
def exact(b,x):assert dig(b)=={k:x[k] for k in ('bytes','sha256','git_blob')}
def put(p,b):p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_bytes(b)
def dump(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
assert not W.exists() and not R.exists()
mf=json.loads((O/'controls/manifest.json').read_bytes());assert dig((O/'controls/manifest.json').read_bytes())['sha256']=='714de06b2e85ba700baa73d028a5aac8714cb745f69512e7ad1704128b77b3ae'
for x in mf['files']:exact((O/x['relative_path']).read_bytes(),x)
oldC=json.loads((O/'controls/config.json').read_bytes());P=json.loads((O/'input/providers.json').read_bytes());N=oldC['targets'][0]['module']
F=O/'stage/attempts/BSixTwoOneObstruction/attempt01';out=json.loads((F/'outcome.json').read_bytes());act=json.loads((F/'strict-build.json').read_bytes())
assert out['status']=='FAILED_PRESERVED' and out['actions']==[act] and act['exit_code']==1 and not act['wall_timeout']
assert not (O/'stage/accepted.json').exists() and not (OR/'lib'/Path(*N.split('.')).with_suffix('.olean')).exists()
rp=json.loads((Q/'review.json').read_bytes());assert rp['passed']==33 and rp['failed']==0 and rp['unresolved_findings']==[]
exact((S/'BSixTwoOneObstruction.lean').read_bytes(),rp['source']);exact((S/'BSixTwoOneObstruction.full4.audit.lean').read_bytes(),rp['audit'])
W.mkdir(parents=True)
replace={'controls/config.json','controls/common.py','controls/run_six_two_one.py','controls/ram_guard.py','controls/ram_delta.json','prepare_ram_retry.py','preflight_ram_retry.py','seal_ram_retry.py','readiness.json','stage/restoration.json'}
source_rel=oldC['targets'][0]['source_path']
for x in mf['files']:
 rel=x['relative_path'];dest=rel
 if rel in replace:dest='reference/failed_v2/'+rel
 elif rel==source_rel:dest='input/native_repair/failed_source.lean'
 elif rel=='controls/source_peer.py':dest='controls/source_peer_original.py'
 elif rel=='controls/provider_authority.py':dest='controls/provider_authority_original.py'
 put(W/dest,(O/rel).read_bytes())
put(W/'reference/failed_v2/controls/manifest.json',(O/'controls/manifest.json').read_bytes())
for p in sorted(F.iterdir()):
 if p.is_file():put(W/'input/native_repair/failure'/p.name,p.read_bytes())
for name in ['prepare_repair.py','BSixTwoOneObstruction.full4.audit.lean','repair_record.json','BSixTwoOneObstruction.lean']:put(W/'input/native_repair/author'/name,(S/name).read_bytes())
for p in sorted(Q.glob('*.json')):put(W/'peers/native_delta'/p.name,p.read_bytes())
put(W/'peers/native_delta/check_review.py',(Q/'check_review.py').read_bytes())
assert len(P['providers'])==124 and oldC['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1)
total=sum(x['object']['bytes'] for x in P['providers'].values());assert shutil.disk_usage('/dev/shm').free>total+32*1024*1024
assert any(l.split()[4]=='/dev/shm' and l.split(' - ')[1].split()[0]=='tmpfs' for l in Path('/proc/self/mountinfo').read_text().splitlines())
R.mkdir(mode=0o700);(W/'stage').mkdir()
copied=[]
for n,x in P['providers'].items():
 row={'module':n}
 for kind,folder,ext in [('source','sources','.lean'),('object','lib','.olean')]:
  rel=Path(folder)/Path(*n.split('.')).with_suffix(ext);p=OR/rel;assert p.is_file() and not p.is_symlink();b=p.read_bytes();exact(b,x[kind]);put(R/rel,b);exact((R/rel).read_bytes(),x[kind]);row[kind]=dict(original_path=str(p),selected_path=str(R/rel),**dig(b))
 copied.append(row)
source=(S/'BSixTwoOneObstruction.lean').read_bytes();audit=(S/'BSixTwoOneObstruction.full4.audit.lean').read_bytes()
put(W/source_rel,source);put(R/source_rel,source);put(R/oldC['targets'][0]['audit_path'],audit)
dump(W/'stage/restoration.json',dict(schema='p196.621.normalized-ram-identity-restoration.v3',status='EXACT124_SOURCES_AND_OBJECTS_COPIED',provider_count=124,object_bytes=total,source=dig(source),audit=dig(audit),ram_stage=str(R),persistent_evidence=str(W/'stage'),pairs=copied,native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0,original_v2_failure=dig((F/'outcome.json').read_bytes()),original_interrupted_v1_status='UNKNOWN_ABANDONED_AFTER_HOST_LOSS'))
C=copy.deepcopy(oldC);C['schema']='p196.621.normalized-ram-native-contract.v3';C['ram_stage']=str(R);C['persistent_evidence_root']=str(W/'stage')
C['targets'][0]['source']=dict(path=str(W/source_rel),**dig(source))
extra=sorted(p for root in [W/'input/native_repair',W/'peers/native_delta'] for p in root.rglob('*') if p.is_file())
C['authority_inputs']+=list(map(rec,extra))
C['native_source_repair']=dict(historical_source=oldC['targets'][0]['source'],selected_source=C['targets'][0]['source'],original_source_peer=rec(W/'controls/source_peer_original.py'),original_provider_authority=rec(W/'controls/provider_authority_original.py'),peer_map=rec(W/'peers/native_delta/path_map.json'),peer_report=rec(W/'peers/native_delta/review.json'),author_repair=rec(W/'input/native_repair/author/repair_record.json'),failure_outcome=rec(W/'input/native_repair/failure/outcome.json'),added_authority_inputs=len(extra),source_plan_status='ORIGINAL_SELECTED_PLAN_LITERAL_WITH_EXPLICIT_NEW_TARGET_PROOF_DELTA')
dump(W/'controls/config.json',C)
common=(O/'controls/common.py').read_text();oldhash=dig((O/'controls/config.json').read_bytes())['sha256'];newhash=dig((W/'controls/config.json').read_bytes())['sha256'];assert common.count(oldhash)==1;common=common.replace(oldhash,newhash);put(W/'controls/common.py',common.encode())
guard=(O/'controls/ram_guard.py').read_text();assert guard.count(str(OR))==1;put(W/'controls/ram_guard.py',guard.replace(str(OR),str(R)).encode())
for src,dst in [('621_normalized_source_peer.py','source_peer.py'),('621_normalized_provider_authority.py','provider_authority.py')]:put(W/'controls'/dst,(D/src).read_bytes())
oldrun=(O/'controls/run_six_two_one.py').read_text();before="schema='p196.six-two-one-ram-native-retry.v2'";after="schema='p196.six-two-one-normalized-ram-native-retry.v3'";assert oldrun.count(before)==1;runner=oldrun.replace(before,after);put(W/'controls/run_six_two_one.py',runner.encode())
gate=lambda s:s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
assert gate(runner)==gate(oldrun)
dump(W/'controls/ram_delta.json',dict(schema='p196.621.normalized-ram-control-delta.v3',runner_edits=[dict(before=before,after=after)],four_gate_body=dig(gate(runner)),four_gate_body_unchanged=True,shared_check_inputs_literal=True,common_diff=''.join(difflib.unified_diff((O/'controls/common.py').read_text().splitlines(True),common.splitlines(True),fromfile='failed_v2/common.py',tofile='selected_v3/common.py')),source_repair_peer=rec(W/'peers/native_delta/path_map.json'),source_byte_delta=99,providers_literal=True,audit_literal=True,original_limits_runtime_literal=True,source_plan_kept_historical=True,added_authority_inputs=len(extra),ram_path=str(R),persistent_evidence=str(W/'stage'),native_actions=0,accepted_provider_replays=0))
for src,dst in [('preflight_621_normalized_ram.py','preflight_ram_retry.py'),('seal_621_normalized_ram.py','seal_ram_retry.py')]:put(W/dst,(D/src).read_bytes())
put(W/'prepare_normalized_ram_retry.py',Path(__file__).read_bytes())
for p in list((W/'controls').glob('*.py'))+list(W.glob('*.py')):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_NO_NATIVE',root=str(W),ram=str(R),providers=124,object_bytes=total,config=rec(W/'controls/config.json'),runner=rec(W/'controls/run_six_two_one.py'),delta=rec(W/'controls/ram_delta.json')),indent=2))
