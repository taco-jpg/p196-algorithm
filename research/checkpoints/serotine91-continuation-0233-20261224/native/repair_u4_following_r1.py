from pathlib import Path
import hashlib,json,re,difflib
B=Path(__file__).resolve().parent
old=(B/'swapped_r_four_next/ElevenSixFourteenSwappedRFourNineFollowing.lean.txt').read_text()
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
assert sha(old)=='3a6e444666257a8c50943b7fefafc3d2f6cffee2c601f0d42ea9627975557772'
changes=[('(hxLower : 4≤x)','(_hxLower : 4≤x)'),('have hPrevious : j-1=i+1 := by dsimp [j,v]; omega','have hPrevious : j-1=i+1 := by dsimp [j,v]')]
new=old
for a,b in changes:
 assert new.count(a)==1
 new=new.replace(a,b)
reverse=new
for a,b in reversed(changes):
 assert reverse.count(b)==1
 reverse=reverse.replace(b,a)
assert reverse==old
public=lambda s:re.findall(r'(?ms)^theorem .*? := by',s)
assert public(new)==public(old)
assert old.count('hxLower')==1
P=B/'u4_following_r1_source';P.mkdir(exist_ok=False)
(P/'original.lean.txt').write_text(old)
(P/'ElevenSixFourteenSwappedRFourNineFollowing.r1.lean.txt').write_text(new)
(P/'ImportedAudit.lean.txt').write_bytes((B/'swapped_r_four_next/ImportedAudit.lean.txt').read_bytes())
(P/'SOURCE.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original3a6e4446',tofile='r1')))
failure=json.loads((B/'u4_following_diagnostic/RESULT.json').read_text())
assert failure['status']=='FAILED_LOCAL_DIAGNOSTIC'
(P/'original_compile.log').write_bytes((B/'u4_following_diagnostic/compile.log').read_bytes())
(P/'original_RESULT.json').write_text(json.dumps(failure,indent=2)+'\n')
record={'status':'NARROW_PROOF_REPAIR_NATIVE_PENDING','source_sha256':sha(new),'source_bytes':len(new.encode()),'original_source_sha256':sha(old),'public_headers_byte_identical':True,'private_scalar_header_alpha_equivalent':'Only unused parameter name hxLower changes to _hxLower; its type and position remain.','audit_unchanged':True,'exact_reversible_changes':changes,'observed_errors':['128:5 unused variable hxLower under warningAsError.','738:46 no goals after dsimp in hPrevious.'],'old_failed_compile_seconds':failure['records'][0]['seconds'],'old_failed_log_sha256':failure['records'][0]['log_sha256'],'canonical_acceptance':False}
(P/'REPAIR.json').write_text(json.dumps(record,indent=2)+'\n')
runner=(B/'run_u4_following_diagnostic.py').read_text()
assert runner.count("P=B/'u4_following_diagnostic'")==1
runner=runner.replace("P=B/'u4_following_diagnostic'","P=B/'u4_following_diagnostic_r1'")
runner=runner.replace("B/'swapped_r_four_next/ElevenSixFourteenSwappedRFourNineFollowing.lean.txt'","B/'u4_following_r1_source/ElevenSixFourteenSwappedRFourNineFollowing.r1.lean.txt'")
assert runner.count(sha(old))==2
runner=runner.replace(sha(old),sha(new))
runner=runner.replace("'source_owner':'7909d478aad02b15f79b18e3882adbdd68020ffc'","'original_source_owner':'7909d478aad02b15f79b18e3882adbdd68020ffc','repaired_source_owner':'PENDING_CHECKPOINT','repair_file':str(B/'u4_following_r1_source/REPAIR.json')")
(B/'run_u4_following_diagnostic_r1.py').write_text(runner)
print(json.dumps(record,indent=2))
