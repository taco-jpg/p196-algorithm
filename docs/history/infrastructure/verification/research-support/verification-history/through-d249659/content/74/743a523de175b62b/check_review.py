from pathlib import Path
import hashlib,json,re,shutil,difflib
V=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root107-six-two-one-ram-native-retry-v2')
S=Path('/workspace/library-files/p196-root107-six-two-one-native-repair-5c8c105226cc')
W=Path(__file__).resolve().parent
O=V/'stage/attempts/BSixTwoOneObstruction/attempt01'
def ident(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(n,j):
 p=W/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(j,indent=2)+'\n');return dict(relative_path=n,**ident(p.read_bytes()))
checks=[]
def need(ok,name):
 checks.append(dict(name=name,passed=bool(ok)))
 if not ok:raise RuntimeError(name)
old=(O/'selected_source.lean').read_bytes();new=(S/'BSixTwoOneObstruction.lean').read_bytes();audit=(S/'BSixTwoOneObstruction.full4.audit.lean').read_bytes()
record=json.loads((S/'repair_record.json').read_bytes());outcome=json.loads((O/'outcome.json').read_bytes());action=json.loads((O/'strict-build.json').read_bytes());log=(O/'strict-build.log').read_bytes()
need(ident(old)==record['old_source'],'old source exact recorded identity')
need(ident(new)==record['new_source'],'selected source exact recorded identity')
need(ident(audit)==record['audit'],'full4 audit exact recorded identity')
need(ident(old)['git_blob']=='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d','old selected pre-native bridge source')
need(ident(new)['git_blob']=='8f6a0ea611aa8f4640d0ba7a6fb641520bc100db','new selected normalized source')
need(ident(audit)['git_blob']=='5c31c07e1630108a2e4803d7d5d40156b11f2a0d','original audit unchanged')
need((O/'selected_audit.lean').read_bytes()==audit,'failed attempt audit literal')
need((V/'sources/P196/Direct196Overflow/BSixTwoOneObstruction.lean').read_bytes()==old,'failed original frozen source literal')
edits=[dict(before='  have emission := oldGrowingEmission q R 3 ad (by decide) (by omega) one\n',after='  change carry q (R-2)=z at far2\n  change carry q (R-3)=f at far3\n  have emission := oldGrowingEmission q R 3 ad (by decide) (by omega) one\n'),dict(before='      have collision : carry q 3=1 := by simpa only [R6,Nat.reduceSub] using far3\n      omega\n',after='      have collision : carry q 3=1 := by simpa only [R6,Nat.reduceSub] using far3\n      change carry q 3=0 at low3\n      omega\n')]
forward=old.decode();inverse=new.decode()
for i,e in enumerate(edits):
 need(forward.count(e['before'])==1,f'forward block {i} unique')
 need(inverse.count(e['after'])==1,f'inverse block {i} unique')
 forward=forward.replace(e['before'],e['after'],1);inverse=inverse.replace(e['after'],e['before'],1)
need(forward.encode()==new,'whole exact forward transformation')
need(inverse.encode()==old,'whole exact inverse transformation')
need(len(new)-len(old)==99,'exact99-byte addition')
need(sum(e['after'].count('change ')-e['before'].count('change ') for e in edits)==3,'exactly three explicit type normalizations')
def headers(b):return re.findall(r'(?ms)^theorem (\w+)\b(.*?)\s*:=',b.decode())
oh=headers(old);nh=headers(new)
need(len(oh)==len(nh)==4,'four complete public theorem types')
for i,(a,b) in enumerate(zip(oh,nh)):need(a==b,f'public theorem {i} complete type literal')
need(old.split(b'\ntheorem ',1)[0]==new.split(b'\ntheorem ',1)[0],'imports/options/private aliases and private prefix literal')
need(re.findall(rb'^#print axioms .*$',old,re.M)==re.findall(rb'^#print axioms .*$',new,re.M),'all four axiom print endpoints literal')
need(not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',new),'no forbidden source constructs introduced')
need(outcome['status']=='FAILED_PRESERVED','original terminal failure retained')
need(len(outcome['actions'])==1 and outcome['actions'][0]==action,'one actual failed action whole record retained')
need(action['name']=='strict-build' and action['status']=='failed' and action['exit_code']==1 and action['wall_timeout'] is False,'actual strict diagnostic and no timeout')
need(action['log_sha256']==hashlib.sha256(log).hexdigest(),'exact original strict log')
need(len(re.findall(rb':\d+:\d+: error:',log))==2 and b':97:4: error:' in log and b':175:6: error:' in log,'two concrete diagnostics at selected proof sites')
need(b'SevenColumn.carry (9 * z) (carry q (R - 3)) = carry q (R - 2)' in log and b'No usable constraints found' in log,'diagnostics match missing definitional normalizations')
need(b'sorryAx' in log,'failed cascade remains explicitly unaccepted')
need(not (V/'stage/accepted.json').exists() and not Path('/dev/shm/p196-5c8c-root107-621-ram-v2/lib/P196/Direct196Overflow/BSixTwoOneObstruction.olean').exists(),'no original acceptance or target object')
need(json.loads((V/'input/host_interruption/outcome.original.json').read_bytes())['status']=='RUNNING','earlier interrupted60305 remains unresolved original RUNNING')
assessments=[
 dict(id='NORM-1',result='PASS',assessment='The two inherited far-carry equalities refer to the same r/R and existing z/f witnesses. q is the local let columnSum r R. The inserted change commands expose definitionally identical types, introducing no equality assumption or witness.'),
 dict(id='NORM-2',result='PASS',assessment='The reverse transition already normalizes R-1-2 using Nat.sub_sub and Nat.reduceAdd. With far2 and far3 stated over q, the unchanged simp-only list rewrites the carry terms shown verbatim in the line97 diagnostic to z and f.'),
 dict(id='NORM-3',result='PASS',assessment='In the width-six corner, far3 already yields carry q 3=1. The inverse cell gives the same low carry at index2+1 equal to0. The new change exposes carry q 3=0 before the unchanged omega contradiction. It does not strengthen the width premise or alter the successor row.'),
 dict(id='SCOPE',result='PASS',assessment='All four complete public types, full4 audit, seven private aliases, imports/options and axiom prints are literal. The whole source inverse verifies that no bytes outside the three type-normalization insertions changed. The original mathematical review is inherited; this focused review does not compile the source or infer acceptance.'),
]
cr=save('checks.json',dict(status='PASS_NARROW_SOURCE_DELTA',passed=len(checks),failed=0,checks=checks,native_actions=0))
ar=save('assessments.json',dict(assessments=assessments,assessment_count=len(assessments)))
report=dict(schema='p196.621.native-normalization-independent-review.v1',status='PASS_NARROW_SOURCE_ONLY_UNCOMPILED',reviewer='/root/lean_environment',source_author='/root',reviewer_candidate_edits=0,original_whole_peer='96693022a141480f0c3f796cb0ec3381e37071a5',source=ident(new),old_source=ident(old),audit=ident(audit),repair_record=ident((S/'repair_record.json').read_bytes()),failure_outcome=ident((O/'outcome.json').read_bytes()),failure_action=ident((O/'strict-build.json').read_bytes()),failure_log=ident(log),exact_edits=edits,public_types=[dict(name=n,complete_type=t) for n,t in nh],passed=len(checks),failed=0,assessment_count=len(assessments),assessments=assessments,unresolved_findings=[],checks=cr,assessment_file=ar,native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0,compiled_candidate=False,native_acceptance=False)
rr=save('review.json',report)
files=[dict(relative_path='check_review.py',**ident(Path(__file__).read_bytes())),cr,ar,rr]
mp=save('path_map.json',dict(schema='p196.source-peer-map.v1',status=report['status'],passed=len(checks),failed=0,assessment_count=len(assessments),unresolved_findings=0,source=ident(new),old_source=ident(old),audit=ident(audit),files=files,native_actions=0))
print(json.dumps(dict(map=mp,report=rr,passed=len(checks),assessments=len(assessments)),indent=2))
