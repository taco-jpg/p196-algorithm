from pathlib import Path
import hashlib,json,shutil

base=Path('/workspace/scratch/f86b97150128/current-recovery/fourteen-three-zero-cut')
old=base/'complete-source';new=base/'audit-corrected-source';new.mkdir(exist_ok=True)
names=['FullTypeAudit.lean.txt','GENERIC_INDEPENDENT_INDEX.json','GenericMirrorTail.lean.txt','GenericMirrorTailAudit.lean.txt','OuterElevenTenEightSeventeenFourteenThreeZeroCut.lean.txt','PUBLIC_TYPES.json','PublicProof.lean.part','RetainedFifthAudit.lean.txt','RetainedFifthSource.lean.txt','SOURCE_SCOPE.json']
for n in names:shutil.copyfile(old/n,new/n)
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
literal=(old/'RetainedFifthAudit.lean.txt').read_text().split('\nexample',1)[1].split(' :=',1)[0]
marker='    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n'
telescope,conclusion=literal.split(marker,1)
types=json.loads((old/'PUBLIC_TYPES.json').read_text());assert telescope+marker==types['source_type'].split(marker,1)[0]+marker
types['retained_literal_conclusion']=conclusion
types['literal_audit_type']=telescope+marker+'    (\n'+conclusion+'\n    ) ∧\n'+types['added_conclusion']
assert ':=' not in types['literal_audit_type'] and '#print' not in types['literal_audit_type']
assert ' :=\n' in json.loads((old/'PUBLIC_TYPES.json').read_text())['literal_audit_type']
audit_prefix=(old/'FullTypeAudit.lean.txt').read_text().split('\nexample',1)[0]
audit=audit_prefix+'\nexample'+types['literal_audit_type']+' := by\n  exact '+types['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms '+types['endpoint']+'\n'
assert audit.count('\nexample')==1 and audit.count('#print axioms')==1 and audit.count(':=')==1
(new/'FullTypeAudit.lean.txt').write_text(audit)
(new/'PUBLIC_TYPES.json').write_text(json.dumps(types,ensure_ascii=False,indent=2)+'\n')
scope=json.loads((old/'SOURCE_SCOPE.json').read_text());scope['audit']=fp(audit);scope['generic_supplier']['native_owner']=64
scope['generic_supplier']['native_ownership_delegation_event']=9935
scope['generic_supplier']['native_execution_claim']='p196-r64-fourteen-three-zero-cut-native-54-2-2/f1'
(new/'SOURCE_SCOPE.json').write_text(json.dumps(scope,ensure_ascii=False,indent=2)+'\n')
mods=[n for n in names if (old/n).read_bytes()!=(new/n).read_bytes()];assert mods==['FullTypeAudit.lean.txt','PUBLIC_TYPES.json','SOURCE_SCOPE.json']
assert (new/'OuterElevenTenEightSeventeenFourteenThreeZeroCut.lean.txt').read_bytes()==(old/'OuterElevenTenEightSeventeenFourteenThreeZeroCut.lean.txt').read_bytes()
inverse={}
for n in mods:
 a=(old/n).read_text();b=(new/n).read_text();lo=0
 while lo<min(len(a),len(b)) and a[lo]==b[lo]:lo+=1
 hi=0
 while hi<min(len(a)-lo,len(b)-lo) and a[-1-hi]==b[-1-hi]:hi+=1
 oldspan=a[lo:len(a)-hi if hi else len(a)];newspan=b[lo:len(b)-hi if hi else len(b)]
 assert a[:lo]+newspan+a[len(a)-hi if hi else len(a):]==b
 assert b[:lo]+oldspan+b[len(b)-hi if hi else len(b):]==a
 inverse[n]={'old':fp(a),'new':fp(b),'offset_characters':lo,'old_span':oldspan,'new_span':newspan,'unchanged_suffix_characters':hi,'forward_exact':True,'inverse_exact':True}
note={'schema':1,'status':'STATIC_ONLY_AUDIT_DELIMITER_CORRECTION','old_candidate':'0971f41fd2a42ac19c76f659c29447c80ff1f315','reviewer':'root/cap_continuation','observed_native_failure':False,'finding':'The retained Fifth audit uses a term proof beginning :=, so splitting only at := by incorrectly included its proof assignment and axiom command in the new literal type.','correction':'Extract the old example type before its first proof assignment delimiter. Preserve the complete actual type; rebuild only the imported audit and dependent type/hash metadata.','modified_paths':mods,'unchanged_paths':[n for n in names if n not in mods],'source_bytes_unchanged':True,'source_type_unchanged':True,'literal_type_now_excludes_proof_and_commands':True,'separate_metadata_update':'Actual Serotine9935 delegated generic first native execution179->64. The source remains uncompiled; precise execution claim is recorded without changing the generic theorem.','inverse':inverse,'native_execution':False,'P196':'UNDECIDED'}
(new/'AUDIT_DELIMITER_CORRECTION.json').write_text(json.dumps(note,ensure_ascii=False,indent=2)+'\n')
shutil.copyfile(__file__,new/'CORRECT_AUDIT_DELIMITER.py')
print(json.dumps({'source':scope['source'],'audit':scope['audit'],'modified':mods,'new_files':2,'native_executed':False}))
