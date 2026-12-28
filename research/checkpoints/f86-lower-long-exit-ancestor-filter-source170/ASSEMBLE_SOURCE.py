from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent
PACKET=ROOT/'packet'
PARENT=Path('/workspace/scratch/uniform-lower-long-exit-carry-ports-0001/packet')
PARENT_NAME='same_u26_nine_one_fourteen_lower_long_exit_carry_ports'
NAME='same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter'
NS='P196.Research.LowerLongExitAncestorFilter'
GENERIC_NAMES=['same_matched_lower_high_triple_impossible','same_eight_lower_high_exit_next_ports','same_four_lower_exit_next_ports']

def fingerprint(text):
 b=text.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def declaration(text,name):
 start=text.index('theorem '+name+'\n');begin=start+len('theorem '+name)
 depth=0;colon=None
 for at in range(begin,len(text)):
  char=text[at]
  if char in '([{':depth+=1
  elif char in ')]}':depth-=1
  elif char==':' and depth==0:colon=at;break
 assert colon is not None
 proof=text.index(' := by',colon);telescope=text[begin:colon]
 args=[];depth=0;group=None
 for at,char in enumerate(telescope):
  if char=='(':
   if depth==0:group=at+1
   depth+=1
  elif char==')':depth-=1
  elif char==':' and depth==1 and group is not None:
   args.extend(telescope[group:at].strip().split());group=None
 return {'start':start,'colon':colon,'proof':proof,'telescope':telescope,'conclusion':text[colon+1:proof].strip(),'args':args}

def literal(text):
 def matched(m):
  index,base=m.group(1),m.group(2)
  return '(A '+index+' = '+base+' + 9 * carry A (V - '+index+') ∧ carry A ('+index+' + 1) = carry A (V - '+index+'))'
 text=re.sub(r'\bMatched A V (\([^()]+\)|[A-Za-z0-9_]+) ([A-Za-z0-9_]+)',matched,text)
 for name,low,high in [('LowerMismatch','1','0'),('UpperMismatch','0','1')]:
  def mismatch(m):
   index=m.group(1)
   return '(A '+index+' = 9 ∧ carry A ('+index+' + 1) = '+low+' ∧ carry A (V - '+index+') = '+high+')'
  text=re.sub(r'\b'+name+r' A V (\([^()]+\)|[A-Za-z0-9_]+)',mismatch,text)
 assert not re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch)\b',text)
 return text

parent=(PARENT/'LowerLongExitCarryPorts.lean').read_text()
parent_audit=(PARENT/'LowerLongExitCarryPortsAudit.lean').read_text()
construction=json.loads((PARENT/'SOURCE_CONSTRUCTION.json').read_text())
generic=(ROOT/'GENERIC_PROOFS.lean.txt').read_text()
public=declaration(parent,PARENT_NAME)
parent_literal=declaration(parent_audit,'literal_'+PARENT_NAME)
gd={n:declaration(generic,n) for n in GENERIC_NAMES}
assert len(public['args'])==51 and public['args']==parent_literal['args']
copy_start=parent.index('private theorem row_bit')
copy_end=parent.index('/- This adapter only instantiates')
copies=parent[copy_start:copy_end]
header=parent[:copy_start].replace('import LowerFirstExitCarryPorts\n','import LowerLongExitCarryPorts\n',1)
header=header.replace('namespace P196.Research.LowerLongExitCarryPorts','namespace '+NS,1)
header+='open P196.Research.LowerLongExitCarryPorts\n\n'
atj=lambda text:re.sub(r'\bi\b','j',text)
eight_conclusion=atj(gd['same_eight_lower_high_exit_next_ports']['conclusion'])
four_conclusion=atj(gd['same_four_lower_exit_next_ports']['conclusion'])
old_extension=construction['new_witness_extension']
extension=old_extension+' ∧\n        (base = 6 → j ≤ 41) ∧\n        (41 < j → base = 4 ∨ base = 7 ∨ base = 8) ∧\n        (41 < j → base = 7 → Q U L j ≠ 7) ∧\n        (41 < j → base = 8 → Q U L j = 15 → '+eight_conclusion+') ∧\n        (41 < j → base = 4 → '+four_conclusion+')'
args=' '.join(public['args'])
proof='''  have previous := P196.Research.LowerLongExitCarryPorts.'''+PARENT_NAME+' '+args+'''
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,
    carries,zeroCase,longResult,shortCases⟩ :=
    previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  have ue := row_bit U L (L - (j + 1)) hU (Nat.sub_le _ _)
  have te := row_bit (T U L) L (L - (j + 1)) hT (Nat.sub_le _ _)
  have re := row_bit (R U L) L (L - (j + 1)) hR (Nat.sub_le _ _)
  have forbidHigh : base ≤ 7 → 10 ≤ T U L j →
      carry U (L - (j + 1)) = 1 →
      carry (T U L) (L - (j + 1)) = 1 →
      carry (R U L) (L - (j + 1)) = 1 → False := by
    intro smallBase largeT uh th rh
    exact same_matched_lower_high_triple_impossible A P U V W L j base
      hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT
      smallBase matchAt pBase lowAfter (by omega) largeT uh th rh
  have sixShort : base = 6 → j ≤ 41 := by
    intro six
    by_cases short : j ≤ 41
    · exact short
    · have longState := longResult (by omega)
      obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
      rcases rows with four | sixRow | seven | eight
      · have eq := four.1
        omega
      · obtain ⟨_base,uh,th,rh,tn,_rn,_qn⟩ := sixRow
        exact False.elim (forbidHigh (by omega) (by omega) uh th rh)
      · have eq := seven.1
        omega
      · have eq := eight.1
        omega
  have remainingBases : 41 < j → base = 4 ∨ base = 7 ∨ base = 8 := by
    intro long
    have longState := longResult long
    obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
    rcases rows with four | six | seven | eight
    · exact Or.inl four.1
    · have short := sixShort six.1
      omega
    · exact Or.inr (Or.inl seven.1)
    · exact Or.inr (Or.inr eight.1)
  have sevenQ : 41 < j → base = 7 → Q U L j ≠ 7 := by
    intro long seven qSeven
    have longState := longResult long
    obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
    rcases rows with four | six | sevenRow | eight
    · have eq := four.1
      omega
    · have eq := six.1
      omega
    · obtain ⟨_base,tValue,_rValue,qValue⟩ := sevenRow
      have uh : carry U (L - (j + 1)) = 1 := by omega
      have th : carry (T U L) (L - (j + 1)) = 1 := by omega
      have rh : carry (R U L) (L - (j + 1)) = 1 := by omega
      exact forbidHigh (by omega) (by omega) uh th rh
    · have eq := eight.1
      omega
  refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,
    carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,?_,?_⟩
  · intro long eight qFifteen
    have longState := longResult long
    obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
    rcases rows with four | six | seven | eightRow
    · have eq := four.1
      omega
    · have eq := six.1
      omega
    · have eq := seven.1
      omega
    · obtain ⟨_base,tValue,_rValue,qValue⟩ := eightRow
      have uh : carry U (L - (j + 1)) = 1 := by omega
      have th : carry (T U L) (L - (j + 1)) = 1 := by omega
      have rh : carry (R U L) (L - (j + 1)) = 1 := by omega
      have matchEight : Matched A V j 8 := by simpa only [eight] using matchAt
      exact same_eight_lower_high_exit_next_ports A P U V W L j
        hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT
        (by omega) matchEight (by omega) lowAfter (by omega) (by omega) uh th rh
  · intro long four
    have longState := longResult long
    obtain ⟨_ul,tl,rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
    rcases rows with fourRow | six | seven | eight
    · obtain ⟨_base,uh,th,rh,tNine,rNine,_qNine⟩ := fourRow
      have matchFour : Matched A V j 4 := by simpa only [four] using matchAt
      exact same_four_lower_exit_next_ports A P U V W L j
        hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT
        matchFour (by omega) lowAfter (by omega) tNine rNine tl rl uh th rh
    · have eq := six.1
      omega
    · have eq := seven.1
      omega
    · have eq := eight.1
      omega
'''
source=header+copies+generic+'\n\ntheorem '+NAME+public['telescope']+':\n    ('+public['conclusion']+') ∧\n    ('+extension+') := by\n'+proof
for n in GENERIC_NAMES+[NAME]:source+='\n#print axioms '+n
source+='\nend '+NS+'\n'
audit_header=parent_audit[:parent_audit.index('theorem literal_same_lower_long_exit_carry_ports')]
audit_header=audit_header.replace('import LowerLongExitCarryPorts\n','import LowerLongExitAncestorFilter\n',1)
audit_header+='open '+NS+'\n\n'
audit=audit_header
for name in GENERIC_NAMES:
 d=gd[name]
 audit+='theorem literal_'+name+literal(d['telescope'])+':\n    '+literal(d['conclusion'])+' := by\n'
 audit+='  simpa only [Matched, LowerMismatch, UpperMismatch] using ('+name+' '+' '.join(d['args'])+')\n\n'
audit+='theorem literal_'+NAME+public['telescope']+':\n    ('+parent_literal['conclusion']+') ∧\n    ('+literal(extension)+') := by\n'
audit+=('  simpa only [Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n'
 '    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n'
 '    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n'
 '    ElevenZeroProfiles] using ('+NAME+' '+args+')\n\n')
for n in GENERIC_NAMES+[NAME]:audit+='#print axioms literal_'+n+'\n'
PACKET.mkdir(parents=True,exist_ok=True)
(PACKET/'LowerLongExitAncestorFilter.lean').write_text(source)
(PACKET/'LowerLongExitAncestorFilterAudit.lean').write_text(audit)
metadata={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source':fingerprint(source),'audit':fingerprint(audit),
 'public_telescope':public['telescope'],'public_arguments':public['args'],
 'generic_interfaces':{n:{'telescope':gd[n]['telescope'],'arguments':gd[n]['args'],'conclusion':gd[n]['conclusion'],
  'literal_telescope':literal(gd[n]['telescope']),'literal_conclusion':literal(gd[n]['conclusion'])} for n in GENERIC_NAMES},
 'parent_source_conclusion':public['conclusion'],'parent_literal_conclusion':parent_literal['conclusion'],
 'prior_witness_extension':old_extension,'new_witness_extension':extension,'new_literal_witness_extension':literal(extension),
 'copied_private_helpers':{'names':['row_bit','row_low','row_high','row_ng','row_grow'],'whole_source_span':copies,'binding':fingerprint(copies),'changed_bytes':0},
 'new_private_helpers':['high_triple_scalar','same_high_triple_next_lower'],
 'same_selected_j_base_run':True,'base_zero_branch_retained_verbatim':True,'terminal_lower_mismatch_explicit':True,
 'entire_parent_conclusion_retained':True,'additional_public_premises':[],'public_guard_count_unchanged':8,'native_executions':0,
 'parent_status':'SOURCE_ONLY_UNCOMPILED_GENUINE_SOURCE_REVIEW_COMPLETE',
 'parent_source_candidate':'45950fe70eb410ec288389a95c8fab237c1804ee','parent_source_readback':'64b5f2fed84dd6269cebc75d63ca2caa4d4a0416',
 'parent_genuine_review':'e7adf054bdf21f5a6ba7285b5727558cce45eb62','parent_genuine_readback':'cc133b15d11b635e342c64d6d0b560ed92ebb78d',
 'required_new_compilation_order':['ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts','LowerLongExitCarryPorts','LowerLongExitAncestorFilter'],
 'carrier_failure':{'commit':'761f29073f504a42be8048df406016441840c124','readback':'fa17c810fe6600c027de9052ae386929e4becf5d','status':'CLOSED_TIMEOUT_NO_OBJECT_CAUSE_UNESTABLISHED'},
 'mathematical_scope':'SAME long first exit: base6 is confined to j<=41; j>41 permits only bases4/7/8; base7 excludes Qj7; base8/Qj15 has three exact next-ancestor ports; base4 has six exact next ports including a terminal-capable lower mismatch. Base0 and all previous results remain verbatim.',
 'no_global_closure':True,'no_new_native_allowance':True}
(PACKET/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(metadata,indent=2)+'\n')
print(json.dumps({'source':metadata['source'],'audit':metadata['audit'],'actual_arity':len(public['args']),'generic_arities':{n:len(gd[n]['args']) for n in GENERIC_NAMES},'native_calls':0}))
