from pathlib import Path
import hashlib,json,difflib,re
L=Path('/workspace/library-files')
W=L/'p196-root105-three-seven-seven-nine-scalar-repair-5c8c105226cc'
O=L/'p196-root104-three-seven-seven-nine-source-5c8c105226cc'
F=L/'p196-research-scratch-5c8c105226cc/root104-three-seven-seven-nine-native-v1/stage/attempts/BThreeSevenSevenNineReturn/attempt01'
def pin(p):
 b=p.read_bytes()
 return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
old=(O/'BThreeSevenSevenNineReturn.lean').read_text()
before='  change (E+c)/10=f at reverse\n  omega\n'
after='  change (E+c)/10=f at reverse\n  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;>\n    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl <;> omega\n'
assert old.count(before)==1
new=old.replace(before,after)
S=W/'BThreeSevenSevenNineReturn.lean';S.write_text(new)
A=W/'BThreeSevenSevenNineReturn.full2.audit.lean';A.write_bytes((O/A.name).read_bytes())
assert old[old.index('def ThreeSevenSevenNineEarlierAt'):]==new[new.index('def ThreeSevenSevenNineEarlierAt'):]
assert old[:old.index(before)]==new[:new.index(after)]
log=F/'strict-build.log'
assert '28:2: error: omega could not prove the goal' in log.read_text()
record=dict(schema='p196.3779.scalar-bit-case-repair.v1',status='SOURCE_ONLY_UNCOMPILED',old_source=pin(O/S.name),new_source=pin(S),audit=pin(A),failed_strict_log=pin(log),exact_change=dict(before=before,after=after),source_delta_bytes=len(new.encode())-len(old.encode()),public_theorems_and_full_predicate_literal=True,remaining_source_literal=True,mathematical_statement='For E<=18 and j,f,c in {0,1}, with l=(E+j)/10, (E+c)/10=f, and 9=(E+j)%10+(3+9*j+f)%10, E=6+9*f and l=f.',repair_reason='Explicit existing j/f bit cases make each modular quotient affine before omega; no hypothesis or conclusion changed.',proof_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
(W/'repair.json').write_text(json.dumps(record,indent=2)+'\n')
(W/'source.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='failed-v1.lean',tofile='scalar-bit-cases-v2.lean')))
rows=[pin(p)|dict(relative_path=p.name,characters=len(p.read_text())) for p in [S,A,W/'repair.json',W/'source.diff',W/'build_repair.py']]
(W/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(dict(source=pin(S),audit=pin(A),record=pin(W/'repair.json'),files=len(rows))))
