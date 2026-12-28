from pathlib import Path
import hashlib,json,re,difflib
B=Path(__file__).resolve().parent;P=B/'packet';P.mkdir(exist_ok=False)
O=Path('/workspace/scratch/root64-refined-linked-normalization122/packet')
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
old=(O/'FULL_SOURCE_REPAIRED.lean.txt').read_text()
name='actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined'
start=old.index('theorem '+name);proof=old.index(':= by',start);prefix=old[:proof]
replacements=[
 ('    unfold TwentiethMiddleRows at hr\n    omega\n','    clear hOld hForward hMiddle hRows21 hU21cases\n    unfold TwentiethMiddleRows at hr\n    omega\n'),
 ('  have hU20lo : 11 ≤ columnSum d L 20 := by omega\n','  have hU20lo : 11 ≤ columnSum d L 20 := by\n    simpa only [hU20eleven] using (Nat.le_refl 11)\n'),
 ('  have hU20hi : columnSum d L 20 ≤ 13 := by omega\n','  have hU20hi : columnSum d L 20 ≤ 13 := by\n    simpa only [hU20eleven] using (show 11 ≤ 13 by decide)\n')]
new=old
for before,after in replacements:
 assert new[proof:].count(before)==1
 new=new[:proof]+new[proof:].replace(before,after,1)
inverse=new
for before,after in reversed(replacements):
 assert inverse.count(after)==1;inverse=inverse.replace(after,before,1)
assert inverse==old and new[:proof]==prefix
pat=r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)'
dm=list(re.finditer(pat,old,re.M));nm=list(re.finditer(pat,new,re.M))
assert len(dm)==len(nm)==50 and [m.group(1) for m in dm]==[m.group(1) for m in nm]
for a,b in zip(dm,nm):
 oldh=old[a.start():old.index(':=',a.start())]
 newh=new[b.start():new.index(':=',b.start())]
 assert oldh==newh
assert old[:start]==new[:start]
assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',new)
audit=(O/'FULL_AUDIT_UNCHANGED.lean.txt').read_bytes()
files={'FULL_SOURCE_BEFORE.lean.txt':old.encode(),'FULL_SOURCE_REPAIRED.lean.txt':new.encode(),'FULL_AUDIT_UNCHANGED.lean.txt':audit,'PUBLIC_HEADER_UNCHANGED.lean.txt':old[start:proof].encode(),'PUBLIC_PROOF_BEFORE.lean.txt':old[proof:].encode(),'PUBLIC_PROOF_REPAIRED.lean.txt':new[proof:].encode(),'EXACT_PUBLIC_DIFF.patch':''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='linked122',tofile='public_context125')).encode(),'BUILD_SOURCE.py':Path(__file__).read_bytes()}
for n,b in files.items():(P/n).write_bytes(b)
record={'schema':1,'status':'PASS_EXACT_THREE_EDIT_PUBLIC_PROOF_SOURCE_CANDIDATE_UNCOMPILED','prior_source_commit':'bc8b112b98e9ddcaf86d538a7d777928b25e6097','failed_full123':'8fd90d42500ce3bfc7c895eaa5be21755916367a','diagnostic124_result':'3eaa611738e3ba1b1d758f627632754b3ba48dc1','source_before':fp(old.encode()),'source_after':fp(new.encode()),'audit':fp(audit),'all50_headers_byte_identical':True,'all49_other_complete_declarations_byte_identical':True,'whole_prefix_through_public_type_byte_identical':True,'full_inverse_restores_old_bytes':True,'edits':[{'before':a,'after':b} for a,b in replacements],'original_arguments':17,'original_premises':14,'original_leading_implications':5,'additional_public_hypotheses':0,'private_bodies_changed':0,'imports_changed':0,'public_proof_changed':True,'mathematical_scope':'Remove five irrelevant prior-conclusion hypotheses only inside hQ19 proof after deriving hr. Replace two immediate U20 inequalities by transport of the existing U20=11 equality. All later proof steps remain byte-identical.','observed_localization':'Diagnostic124 reached final public theorem after49 preceding declaration markers without Lean error; process killed there. The exact failing tactic and external kill cause are not asserted.','native_processes':0,'P196':'UNDECIDED'}
(P/'SOURCE_COMPARISON.json').write_text(json.dumps(record,indent=2)+'\n')
(B/'PACKET_MANIFEST.json').write_text(json.dumps({p.name:fp(p.read_bytes()) for p in sorted(P.iterdir())},indent=2)+'\n')
print(json.dumps({'status':record['status'],'source':record['source_after'],'files':len(list(P.iterdir())),'private_changes':0,'header_changes':0,'native_processes':0}))
