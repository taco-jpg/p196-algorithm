from pathlib import Path
import hashlib,json,difflib,re
L=Path('/workspace/library-files')
O=L/'p196-root105-six-two-one-source-5c8c105226cc'
W=Path(__file__).resolve().parent
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
old=(O/'BSixTwoOneObstruction.lean').read_text()
edits=[('    A [B] positive upper dead q K ad (by change 2≤K; omega) head2','    A [B] positive (by omega) dead q K ad (by change 2≤K; omega) head2'),('    reverse current).2','    reverse (by simpa only [SevenColumn.lowDigit,Nat.zero_add] using current)).2')]
new=old
for a,b in edits:
 assert new.count(a)==1
 new=new.replace(a,b)
S=W/'BSixTwoOneObstruction.lean';S.write_text(new)
A=W/'BSixTwoOneObstruction.full4.audit.lean';A.write_bytes((O/A.name).read_bytes())
headers=lambda s:re.findall(r'^theorem .*? := by',s,re.M|re.S)
assert headers(old)==headers(new)
findings=L/'p196-root105-six-two-one-review-5c8c105226cc/initial_findings.json'
record=dict(schema='p196.six-two-one.pre-native-peer-repair.v1',status='SOURCE_ONLY_UNCOMPILED',original_source=pin(O/S.name),selected_source=pin(S),unchanged_full4_audit=pin(A),independent_findings=pin(findings),exact_edits=[dict(before=a,after=b) for a,b in edits],public_headers_literal=True,delta_bytes=len(new.encode())-len(old.encode()),reason='Bridge the accepted mode helper A<=9 from the stronger available A<=8, and normalize lowDigit plus zero before applying the accepted growing bound.',native_attempts=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
(W/'repair.json').write_text(json.dumps(record,indent=2)+'\n')
(W/'source.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='source-peer-v1.lean',tofile='source-peer-bridges-v2.lean')))
plan=json.loads((O/'dependency_plan.json').read_text())
plan['target']['source']=pin(S);plan['target']['audit']=pin(A)
plan['pre_native_repair']=pin(W/'repair.json')
plan['original_source_plan']=pin(O/'dependency_plan.json')
(W/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
rows=[pin(p)|dict(relative_path=p.name,characters=len(p.read_text())) for p in [S,A,W/'repair.json',W/'source.diff',W/'dependency_plan.json',W/'build_repair.py']]
(W/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(dict(source=pin(S),repair=pin(W/'repair.json'),plan=pin(W/'dependency_plan.json'),public_headers_literal=True)))
