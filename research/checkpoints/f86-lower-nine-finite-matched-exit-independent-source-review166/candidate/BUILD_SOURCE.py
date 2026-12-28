from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
parentroot=Path('/workspace/scratch/root468-lower-nine-reflected-zero165/source_packet')
parent=(parentroot/'LowerNineReflectedZeroExclusion.lean').read_text()
parentaudit=(parentroot/'LowerNineReflectedZeroExclusionAudit.lean').read_text()
draft=(root/'LowerNineFiniteDraft.lean').read_text()
module='LowerNineFiniteMatchedExit'
oldname='same_u26_nine_one_fourteen_lower_nine_eighteen_excluded'
newname='same_u26_nine_one_fourteen_lower_has_finite_matched_exit'
genericnames=['one_zero_head_forces_eight','same_lower_nine_has_finite_matched_exit']
def split_header(t):
 depth=0
 for k,c in enumerate(t):
  if c in '({[':depth+=1
  elif c in ')}]':depth-=1
  elif c==':' and depth==0:return t[:k].strip(),t[k+1:].strip()
 raise ValueError('Missing top-level type')
def decl(s,name):
 start=s.index('theorem '+name)+len('theorem '+name)
 return s[start:s.index(':=',start)].strip()
def arguments(h):
 depth=0;start=None;names=[]
 for k,c in enumerate(h):
  if c=='(':
   if depth==0:start=k+1
   depth+=1
  elif c==')':
   depth-=1
   if depth==0:names.extend(h[start:k].split(':',1)[0].split())
 assert depth==0;return names
def expand(s):
 s=re.sub(r'LowerMismatch A V ([a-z]+|\d+)',lambda m:'(A '+m[1]+' = 9 ∧ carry A ('+m[1]+' + 1) = 1 ∧ carry A (V - '+m[1]+') = 0)',s)
 s=re.sub(r'Matched A V ([a-z]+|\d+) base',lambda m:'(A '+m[1]+' = base + 9 * carry A (V - '+m[1]+') ∧ carry A ('+m[1]+' + 1) = carry A (V - '+m[1]+'))',s)
 return s
header,parentconclusion=split_header(decl(parent,oldname));args=arguments(header);assert len(args)==51
guard='''Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9)'''
proof=''' := by
  have previous := P196.Research.LowerNineReflectedZeroExclusion.OLDNAME ARGS
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zero lower36 lower37
  have interior := previous.1.1.2 pTen qEleven uSixteen qTen zero
  have branch := interior.2.2 lower36
  rcases branch with matched | continuing
  · obtain ⟨base,_positive,bound,matchAt,_pBase,_uBase,_back,_low,_inner,_word⟩ := matched
    have baseEq := matchAt.1
    have backZero := lower37.2.2
    rw [backZero,Nat.mul_zero,Nat.add_zero] at baseEq
    have nine := lower37.1
    omega
  · obtain ⟨_sameLower,pNine,_values,low38,_backA⟩ := continuing
    exact same_lower_nine_has_finite_matched_exit A P U V W L 37
      hA hP hU hT hR hWV hLW interior.1 hA0 hGrowA hGrowP hAP hPU
      hcU hcT hcR headNotEight pNine low38 lower37
'''.replace('OLDNAME',oldname).replace('ARGS',' '.join(args))
prefix=parent[:parent.index('private theorem reflected_step')]
prefix=prefix.replace('import UpperTenLowerNineSuccessor','import LowerNineReflectedZeroExclusion').replace('namespace P196.Research.LowerNineReflectedZeroExclusion','namespace P196.Research.'+module)
prefix+='open P196.Research.LowerNineReflectedZeroExclusion\n\n'
generics=draft[draft.index('private theorem row_bit'):draft.index('#print axioms')]
source=prefix+generics+'theorem '+newname+'\n    '+header+' :\n    ('+parentconclusion+') ∧\n    ('+guard+')'+proof+'\n'
source+='\n'.join('#print axioms '+x for x in genericnames+[newname])+'\nend P196.Research.'+module+'\n'
auditprefix=parentaudit[:parentaudit.index('theorem literal_')].replace('import LowerNineReflectedZeroExclusion','import '+module)
audit=auditprefix+'open P196.Research.'+module+'\n\n'
for name in genericnames:
 t=decl(draft,name);h,_=split_header(t);a=arguments(h)
 application=name+' '+' '.join(a)
 proofline=('exact '+application) if name=='one_zero_head_forces_eight' else ('simpa only [LowerMismatch, Matched] using ('+application+')')
 audit+='theorem literal_'+name+'\n    '+expand(t)+' := by\n  '+proofline+'\n\n'
expandedheader,expandedparent=split_header(decl(parentaudit,'literal_'+oldname))
assert arguments(expandedheader)==args
aliases=parentaudit[parentaudit.rindex('simpa only [')+len('simpa only ['):];aliases=aliases[:aliases.index('] using')]
audit+='theorem literal_'+newname+'\n    '+expandedheader+' :\n    ('+expandedparent+') ∧\n    ('+expand(guard)+') := by\n  simpa only ['+aliases+'] using ('+newname+' '+' '.join(args)+')\n\n'
audit+='\n'.join('#print axioms literal_'+x for x in genericnames+[newname])+'\n'
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
assert not re.search(r'\b(sorry|admit|axiom)\b',source+'\n'+audit)
assert arguments(split_header(decl(source,newname))[0])==args
assert '('+parentconclusion+') ∧' in source and '('+expandedparent+') ∧' in audit
record={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source':pin(source),'audit':pin(audit),'parent_checked':'4617c1ad731b138ebd94771e6d9a78fb9502ab9a','parent_readback':'2ea62dfa2d5afbf32ddc26ddd4ca9a365c8143e7','parent_module':'LowerNineReflectedZeroExclusion','public_names':genericnames+[newname],'generic_arguments':[arguments(split_header(decl(draft,x))[0]) for x in genericnames],'actual_arguments':args,'actual_argument_count':51,'complete_source_parent_retained':pin(parentconclusion),'complete_literal_parent_retained':pin(expandedparent),'new_actual_public_premises':0,'new_explicit_returned_guard':'Q U L 0 != 8','original17_can_supply_Q0_11':'Not yet composed in this packet','base_zero_still_allowed':True,'finite_descent_measure':'V-k','native_executions':0,'P196':'UNDECIDED'}
packet=root/'source_packet';packet.mkdir(exist_ok=True)
(packet/(module+'.lean')).write_text(source);(packet/(module+'Audit.lean')).write_text(audit)
(packet/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(record,indent=2)+'\n')
(packet/'BUILD_SOURCE.py').write_text(Path(__file__).read_text());(packet/'LowerNineFiniteDraft.lean').write_text(draft)
print(json.dumps(record))
