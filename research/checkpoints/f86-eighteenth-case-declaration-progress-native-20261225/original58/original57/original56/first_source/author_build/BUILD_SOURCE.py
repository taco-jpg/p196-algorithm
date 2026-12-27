from pathlib import Path
import hashlib,json

base=Path('/workspace/scratch/f86b97150128/current-recovery/fourteen-three-zero-cut/audit-corrected-source')
here=Path('/workspace/scratch/f86b97150128/current-recovery/audit-three-fifteenth')
out=here/'packet'
old_module='OuterElevenTenEightSeventeenFourteenThreeZeroCut'
new_module='OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport'
old_endpoint='actual196_0001000_ten_eight_seventeen_fourteen_three_zero_cut'
new_endpoint='actual196_0001000_ten_eight_seventeen_fourteen_three_fifteenth_support'
namespace='P196.Actual196NongrowthAdjacency.'
old=(base/(old_module+'.lean.txt')).read_text()
audit=(base/'FullTypeAudit.lean.txt').read_text()
assert len(old.encode())==32012 and hashlib.sha256(old.encode()).hexdigest()=='52780be4faa6559f03a07d714a83daf8f73b8de88bdb69d360232d21a7ce4782'
assert len(audit.encode())==8521 and hashlib.sha256(audit.encode()).hexdigest()=='464c1c16b5171f67fed1ead9c33252ededa9c77cdac402d5a688d6a9978df34d'
copied=old[old.index('private theorem first_eight_coordinates'):old.index('theorem '+old_endpoint)]
opens=old[old.index('open DecimalDigits'):old.index('private theorem first_eight_coordinates')]
decl=old[old.index('theorem '+old_endpoint):]
old_header=decl.split(' := by\n',1)[0]
prefix,old_conclusion=old_header.split('columnSum d L 9 = 17 →\n',1)
prefix=prefix.replace('theorem '+old_endpoint,'theorem '+new_endpoint,1)+'columnSum d L 9 = 17 →\n'
extra=(here/'NewConclusion.lean.part').read_text().rstrip('\n')
new_header=prefix+'    (\n'+old_conclusion+'\n    ) ∧\n'+extra
proof=(here/'NewPublicProof.lean.part').read_text().rstrip('\n')
lemmas=(here/'NewLemmas.lean.part').read_text().rstrip('\n')+'\n\n'
text='import '+namespace+old_module+'\n\n'
text+='/-!\nSOURCE_ONLY_UNCOMPILED. Correlated column15 support for the SAME original196 U14=3 branch.\nThe entire ThreeZeroCut conclusion is retained. Its generic supplier and consumer remain\nuncompiled dependencies at this source freeze. No new premise or numerical model is used.\n-/\n'
text+='namespace '+namespace+new_module+'\n\n'+opens+copied+lemmas+new_header+' := by\n'+proof+'\n\n'
text+='#print axioms '+new_endpoint+'\n\nend '+namespace+new_module+'\n'
audit_header=audit[audit.index('example\n'):].split(' := by\n',1)[0]
audit_prefix,audit_conclusion=audit_header.split('columnSum d L 9 = 17 →\n',1)
new_audit_header=audit_prefix+'columnSum d L 9 = 17 →\n    (\n'+audit_conclusion+'\n    ) ∧\n'+extra
new_audit='import '+namespace+new_module+'\n\n'+opens+new_audit_header+' := by\n'
new_audit+='  exact '+namespace+new_module+'.'+new_endpoint+'\n'
new_audit+='    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n'
new_audit+='#print axioms '+namespace+new_module+'.'+new_endpoint+'\n'
def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
(out/(new_module+'.lean.txt')).write_text(text)
(out/'FullTypeAudit.lean.txt').write_text(new_audit)
types={'schema':1,'module':namespace+new_module,'endpoint':namespace+new_module+'.'+new_endpoint,'original_binders':17,'original_premises':14,'conclusion_implications':5,'complete_source_type':new_header[len('theorem '+new_endpoint):],'complete_literal_audit_type':new_audit_header[len('example'):],'old_complete_source_type':old_header[len('theorem '+old_endpoint):],'old_complete_literal_audit_type':audit_header[len('example'):],'old_conclusion':old_conclusion,'old_literal_conclusion':audit_conclusion,'new_appendix':extra,'source':fp(text),'audit':fp(new_audit),'exact_copied_private_prefix':fp(copied)}
(out/'PUBLIC_TYPES.json').write_text(json.dumps(types,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'source':fp(text),'audit':fp(new_audit),'copied':fp(copied),'module':namespace+new_module,'endpoint':types['endpoint']},ensure_ascii=False))
