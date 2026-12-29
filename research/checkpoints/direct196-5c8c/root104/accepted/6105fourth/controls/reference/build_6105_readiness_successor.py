from pathlib import Path
import ast,difflib,hashlib,json,types
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
O=B/'root103-six-ten-five-fourth-native-v1'
W=B/'root103-six-ten-five-fourth-native-readiness-v2'
assert not W.exists()
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def put(p,b):p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_bytes(b)
def write(p,x):put(p,(json.dumps(x,indent=2)+'\n').encode())
oldready=json.loads((O/'readiness.json').read_bytes())
assert oldready['status']=='FAILED_READONLY_PREPARATION' and oldready['passed']==5879 and oldready['failed']==1
assert not (O/'stage/attempts').exists() and not (O/'stage/accepted.json').exists()
seed=json.loads((O/'capsule_inputs.json').read_bytes())
for f in seed['files']:
 b=(O/f['relative_path']).read_bytes();assert dig(b)=={k:f[k] for k in ('bytes','sha256','git_blob')};put(W/f['relative_path'],b)
oldfiles=sorted(p for p in O.rglob('*') if p.is_file() and '__pycache__' not in p.parts and not str(p.relative_to(O)).startswith('stage/lib/'))
for p in oldfiles:put(W/'reference/readiness_v1'/p.relative_to(O),p.read_bytes())
write(W/'reference/readiness_v1_capture.json',dict(schema='p196.6105fourth.failed-readiness-capture.v1',status='ORIGINAL_READONLY_FAILURE_PRESERVED',original_root=str(O),files=[dict(original_relative_path=str(p.relative_to(O)),selected_copy=rec(W/'reference/readiness_v1'/p.relative_to(O))) for p in oldfiles],raw_existing_provider_objects_not_duplicated=True,original_stage_object_identities=rec(W/'reference/readiness_v1/stage/restoration.json'),native_actions=0))
p=W/'controls/source_peer.py';old=p.read_text();before="p['status']=='SOURCE_ONLY_TWO_PENDING_PARENTS'";after="p['status']=='SOURCE_ONLY_WITH_TWO_PENDING_PARENTS'";assert old.count(before)==1
new=old.replace(before,after,1);assert new.replace(after,before,1)==old
p.write_text(new);ast.parse(new)
write(W/'input/source_peer_label_repair.json',dict(schema='p196.6105fourth.readiness-label-delta.v1',status='EXACT_LITERAL_SCHEMA_LABEL_CORRECTION_BEFORE_NATIVE',original_peer_binding=dig(old.encode()),selected_peer_binding=dig(new.encode()),original_readiness=dig((O/'readiness.json').read_bytes()),expected_plan_status='SOURCE_ONLY_WITH_TWO_PENDING_PARENTS',different_source_map_status='SOURCE_ONLY_TWO_PENDING_PARENTS',forward=before,inverse=after,whole_inverse_exact=True,source_changed=False,audit_changed=False,authority_helper_changed=False,four_action_bodies_changed=False,resource_limits_changed=False,native_actions=0))
put(W/'reference/source_peer_label.diff',''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original-v1/source_peer.py',tofile='selected-v2/source_peer.py')).encode())
module=types.ModuleType('source_peer_label_corrected');exec(compile(new,str(p),'exec'),module.__dict__)
checks=[]
def need(ok,msg):checks.append(dict(check=msg,passed=bool(ok)));assert ok,msg
def exact(b,p):need(dig(b)=={k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')},'complete file identity')
result=module.verify_source_peers(json.loads((O/'controls/config.json').read_bytes()),O,exact,need)
write(W/'input/source_peer_label_validation.json',dict(schema='p196.6105fourth.corrected-peer-binding-check.v1',status='PASS',passed=len(checks),failed=0,checks=checks,result=result,scope='Repaired metadata adapter over the exact existing selected source/audit/peer; no mathematical re-review or native invocation.',native_actions=0))
put(W/'reference/build_6105_readiness_successor.py',Path(__file__).read_bytes())
files=sorted(p for p in W.rglob('*') if p.is_file() and '__pycache__' not in p.parts)
write(W/'capsule_inputs.json',dict(schema='p196.6105fourth.preparation-seed.v2',status='SOURCE_AND_AUTHORITY_READY_NO_NATIVE',files=[rec(p) for p in files],native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
print(json.dumps(dict(status='FRESH_READINESS_SUCCESSOR_ASSEMBLED',files=len(files),preserved_original_text_files=len(oldfiles),corrected_metadata_checks=len(checks),source_peer=rec(p) if False else rec(W/'controls/source_peer.py'),native_actions=0),indent=2))
