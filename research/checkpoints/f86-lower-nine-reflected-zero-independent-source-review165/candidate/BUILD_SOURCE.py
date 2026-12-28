from pathlib import Path
import hashlib,json,re

root=Path(__file__).resolve().parent
parentroot=Path('/workspace/scratch/root468-following-lower-canonical-retry164/source')
parent=(parentroot/'UpperTenLowerNineSuccessor.lean').read_text()
oldaudit=(parentroot/'UpperTenLowerNineSuccessorAudit.lean').read_text()
draft=(root/'LowerNineGenericDraft.lean').read_text()
module='LowerNineReflectedZeroExclusion'
oldname='same_u26_nine_one_fourteen_upper_ten_lower_nine_successor'
newname='same_u26_nine_one_fourteen_lower_nine_eighteen_excluded'
genericnames=['same_lower_nine_reflected_carry_one','same_lower_nine_next_eighteen_impossible']

def split_header(t):
    depth=0
    for k,ch in enumerate(t):
        if ch in '({[':depth+=1
        elif ch in ')}]':depth-=1
        elif ch==':' and depth==0:return t[:k].strip(),t[k+1:].strip()
    raise ValueError('No top-level type colon')

def decl(s,name):
    start=s.index('theorem '+name)+len('theorem '+name)
    return s[start:s.index(':=',start)].strip()

def arguments(header):
    depth=0;start=None;names=[]
    for k,ch in enumerate(header):
        if ch=='(':
            if depth==0:start=k+1
            depth+=1
        elif ch==')':
            depth-=1
            if depth==0:names.extend(header[start:k].split(':',1)[0].split())
    assert depth==0
    return names

header,conclusion=split_header(decl(parent,oldname))
args=arguments(header)
assert len(args)==51
guard='P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →\n      LowerMismatch A V 36 → LowerMismatch A V 37 → U 38 ≠ 18'
fulltype=header+' :\n    ('+conclusion+') ∧\n    ('+guard+')'
actualproof=''' := by
  have previous := P196.Research.UpperTenLowerNineSuccessor.OLDNAME ARGS
  refine ⟨previous,?_⟩
  intro pTen qEleven uSixteen qTen zero lower36 lower37 eighteen
  have current := previous.2 pTen qEleven uSixteen qTen zero lower36
  have room38 : 38 < V := current.1
  have alternatives := (current.2 lower37).2
  rcases alternatives with matched | continuing
  · obtain ⟨base,_positive,bounded,_matched,_pBase,uBase,_backP,_lowP,_inner,_word⟩ := matched
    omega
  · obtain ⟨lower38,pNine,values,low39,_backA⟩ := continuing
    have backOne := same_lower_nine_reflected_carry_one A P U V W L 38
      hA hP hWV hLW room38 hA0 hGrowA hGrowP hAP hPU pNine low39 lower38
    rcases values with ⟨uNine,_back⟩ | ⟨_uEighteen,backZero⟩ <;> omega
'''.replace('OLDNAME',oldname).replace('ARGS',' '.join(args))
prefix=parent[:parent.index('private theorem row_bit')]
prefix=prefix.replace('import UpperTenLowerReturnInterior','import UpperTenLowerNineSuccessor').replace('namespace P196.Research.UpperTenLowerNineSuccessor','namespace P196.Research.'+module)
prefix+='open P196.Research.UpperTenLowerNineSuccessor\n\n'
generic=draft[draft.index('private theorem reflected_step'):draft.index('#print axioms')]
source=prefix+generic+'theorem '+newname+'\n    '+fulltype+actualproof+'\n'
source+='\n'.join('#print axioms '+n for n in genericnames+[newname])+'\nend P196.Research.'+module+'\n'

auditprefix=oldaudit[:oldaudit.index('example')].replace('import UpperTenLowerNineSuccessor','import '+module)
auditprefix+='open P196.Research.'+module+'\n\n'
audit=auditprefix
for name in genericnames:
    t=decl(draft,name);h,_=split_header(t);a=arguments(h)
    literal=t.replace('LowerMismatch A V i','(A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0)')
    audit+='theorem literal_'+name+'\n    '+literal+' := by\n  simpa only [LowerMismatch] using ('+name+' '+' '.join(a)+')\n\n'
start=oldaudit.rindex('example')+len('example')
expanded=oldaudit[start:oldaudit.index(':=',start)].strip()
expandedheader,expandedconclusion=split_header(expanded)
assert arguments(expandedheader)==args
expandedguard=guard
for i in [36,37]:
    expandedguard=expandedguard.replace('LowerMismatch A V '+str(i),'(A '+str(i)+' = 9 ∧ carry A ('+str(i)+' + 1) = 1 ∧ carry A (V - '+str(i)+') = 0)')
aliases=oldaudit[oldaudit.rindex('simpa only [')+len('simpa only ['):]
aliases=aliases[:aliases.index('] using')]
audit+='theorem literal_'+newname+'\n    '+expandedheader+' :\n    ('+expandedconclusion+') ∧\n    ('+expandedguard+') := by\n  simpa only ['+aliases+'] using ('+newname+' '+' '.join(args)+')\n\n'
audit+='\n'.join('#print axioms literal_'+n for n in genericnames+[newname])+'\n'

packet=root/'source_packet';packet.mkdir(exist_ok=True)
(packet/(module+'.lean')).write_text(source)
(packet/(module+'Audit.lean')).write_text(audit)
def binding(s):
    b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
record={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','parent_checked':'39098c5f440c4258a8d8d4550306384fbd0ecf0b','parent_readback':'e59adb3b486d6d0c71d40a537643394e834f7061','source':binding(source),'audit':binding(audit),'generic_names':genericnames,'actual_name':newname,'actual_parameters':args,'actual_parameter_count':51,'complete_parent_conclusion_first_conjunct':True,'parent_conclusion':binding(conclusion),'expanded_parent_conclusion':binding(expandedconclusion),'new_caller_premises':0,'source_changes_to_parent':0,'strong_induction_measure':'V-k','claim':'SAME lower-nine phase with lowPafter0 has reflectedP1; next18 is impossible. Actual full51 retains entire checked parent and excludes U38=18 under existing guards.','proof_status':'UNCOMPILED; candidate theorem not yet accepted','native_executions':0,'P196':'UNDECIDED'}
(packet/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(record,indent=2)+'\n')
(packet/'BUILD_SOURCE.py').write_text(Path(__file__).read_text())
(packet/'LowerNineGenericDraft.lean').write_text(draft)
print(json.dumps(record))
