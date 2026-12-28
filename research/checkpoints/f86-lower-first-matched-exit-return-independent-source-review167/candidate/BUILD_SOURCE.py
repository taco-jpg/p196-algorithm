from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
p=Path('/workspace/scratch/root468-lower-nine-finite-exit166-correction01/source_packet')
parent=(p/'LowerNineFiniteMatchedExit.lean').read_text();pa=(p/'LowerNineFiniteMatchedExitAudit.lean').read_text()
draft=(root/'LowerMatchedExitReturnDraft.lean').read_text()
module='LowerNineMatchedExitReturn';old='same_u26_nine_one_fourteen_lower_has_finite_matched_exit';new='same_u26_nine_one_fourteen_lower_matched_exit_return';generic='same_lower_first_matched_exit_return'
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def decl(s,n):
 start=s.index('theorem '+n)+len('theorem '+n);return s[start:s.index(':=',start)].strip()
def split(t):
 depth=0
 for i,c in enumerate(t):
  if c in '({[':depth+=1
  elif c in ')}]':depth-=1
  elif c==':' and depth==0:return t[:i].strip(),t[i+1:].strip()
 raise ValueError('No top-level colon')
def args(h):
 depth=0;start=0;out=[]
 for i,c in enumerate(h):
  if c=='(':
   if depth==0:start=i+1
   depth+=1
  elif c==')':
   depth-=1
   if depth==0:out.extend(h[start:i].split(':',1)[0].split())
 assert depth==0;return out
def last_conj(s):
 depth=0;at=None
 for i,c in enumerate(s):
  if c in '({[':depth+=1
  elif c in ')}]':depth-=1
  elif c=='∧' and depth==0:at=i
 assert at is not None;return s[at+1:].strip()
def expand(s):
 idx=r'(\([^()]+\)|[a-zA-Z]+|\d+)'
 for word,low,high in [('LowerMismatch','1','0'),('UpperMismatch','0','1')]:
  s=re.sub(word+r' A V '+idx,lambda m:'(A '+m[1]+' = 9 ∧ carry A ('+m[1]+' + 1) = '+low+' ∧ carry A (V - '+m[1]+') = '+high+')',s)
 s=re.sub(r'Matched A V '+idx+r' (nextBase|base)',lambda m:'(A '+m[1]+' = '+m[2]+' + 9 * carry A (V - '+m[1]+') ∧ carry A ('+m[1]+' + 1) = carry A (V - '+m[1]+'))',s)
 return s
h,pc=split(decl(parent,old));a=args(h);gh,gc=split(decl(draft,generic));ga=args(gh)
assert len(a)==51 and len(ga)==25
oldguard=last_conj(pc);assert oldguard[0]=='(' and oldguard[-1]==')'
guard=oldguard[1:-1]+' ∧\n        ('+gc+')'
prefix=parent[:parent.index('private theorem row_bit')].replace('import LowerNineReflectedZeroExclusion','import LowerNineFiniteMatchedExit').replace('namespace P196.Research.LowerNineFiniteMatchedExit','namespace P196.Research.'+module)
prefix+='open P196.Research.LowerNineFiniteMatchedExit\n\n'
body=draft[draft.index('private theorem row_bit'):draft.index('#print axioms')]
proof=''' := by
  have previous := P196.Research.LowerNineFiniteMatchedExit.OLD ARGS
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zero lower36 lower37
  obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU⟩ :=
    previous.2 headNotEight pTen qEleven uSixteen qTen zero lower36 lower37
  have next := same_lower_first_matched_exit_return A P U V W L 37 j base
    hA hP hWV hLW inner hA0 hGrowA hGrowP hAP hPU bound matchAt pBase lowAfter after run
  exact ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,next⟩
'''.replace('OLD',old).replace('ARGS',' '.join(a))
source=prefix+body+'theorem '+new+'\n    '+h+' :\n    ('+pc+') ∧\n    ('+guard+')'+proof+'\n#print axioms '+generic+'\n#print axioms '+new+'\nend P196.Research.'+module+'\n'
ah,ac=split(decl(pa,'literal_'+old));assert args(ah)==a
aprefix=pa[:pa.index('theorem literal_')].replace('import LowerNineFiniteMatchedExit','import '+module)+'open P196.Research.'+module+'\n\n'
aliases=pa[pa.rindex('simpa only [')+len('simpa only ['):];aliases=aliases[:aliases.index('] using')];aliaslist=[x.strip() for x in aliases.split(',')]
for x in ['UpperMismatch','LowerMismatch','Matched']:
 if x not in aliaslist:aliaslist.append(x)
audit=aprefix+'theorem literal_'+generic+'\n    '+expand(decl(draft,generic))+' := by\n  simpa only [LowerMismatch, UpperMismatch, Matched] using ('+generic+' '+' '.join(ga)+')\n\n'
audit+='theorem literal_'+new+'\n    '+ah+' :\n    ('+ac+') ∧\n    ('+expand(guard)+') := by\n  simpa only ['+', '.join(aliaslist)+'] using ('+new+' '+' '.join(a)+')\n\n'
audit+='#print axioms literal_'+generic+'\n#print axioms literal_'+new+'\n'
assert not re.search(r'\b(sorry|admit|axiom)\b',source+'\n'+audit)
assert '('+pc+') ∧' in source and '('+ac+') ∧' in audit
assert split(decl(source,new))[0]==h and split(decl(audit,'literal_'+new))[0]==ah
assert not re.search(r'\b(LowerMismatch|UpperMismatch|Matched)\b',expand(decl(draft,generic)))
record={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source':pin(source),'audit':pin(audit),'checked_parent':'1b4a9f5dfd38c9c511437d38ab71d23c0db62dad','checked_parent_readback':'0e1e838a79cdeb43728a76c8aba3b6560b7df9d1','public_names':[generic,new],'public_arguments':[ga,a],'public_argument_counts':[25,51],'entire_parent_source_conclusion':pin(pc),'entire_parent_literal_conclusion':pin(ac),'same_parent_j_base_and_run_used':True,'finite_descent_reruns':0,'new_actual_premises':0,'old_eight_returned_guards_retained':True,'base_zero_retained':True,'lower_successor_eliminated':True,'matched_or_upper_alternatives_both_retained':True,'next_matched_base_zero_retained':True,'original17_composition':False,'native_executions':0,'P196':'UNDECIDED'}
packet=root/'source_packet';packet.mkdir(exist_ok=True)
for name,body in [(module+'.lean',source),(module+'Audit.lean',audit),('LowerMatchedExitReturnDraft.lean',draft),('BUILD_SOURCE.py',Path(__file__).read_text())]:(packet/name).write_text(body)
(packet/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(record,indent=2)+'\n')
(root/'MANIFEST.json').write_text(json.dumps({f.name:pin(f.read_text()) for f in sorted(packet.iterdir())},indent=2)+'\n')
print(json.dumps(record))
