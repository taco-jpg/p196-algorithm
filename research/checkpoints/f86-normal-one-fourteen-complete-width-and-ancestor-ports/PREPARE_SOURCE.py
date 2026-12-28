import hashlib,json,pathlib
B=pathlib.Path(__file__).resolve().parent;parent=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-exit-0002')
oldname='same_u26_nine_one_fourteen_successor';newname='same_u26_nine_one_fourteen_complete_ports'
interface=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())[oldname]
def split(h):
 depth=0
 for i,c in enumerate(h):
  if c=='(':depth+=1
  elif c==')':depth-=1
  elif c==':' and depth==0:return h[:i],h[i+1:].strip()
 raise ValueError('Missing public colon')
prefix,conclusion=split(interface['header']);literal_prefix,literal_conclusion=split(interface['literal_audit_header'])
prefix=prefix.replace(oldname,newname);literal_prefix=literal_prefix.replace(oldname,newname)
definition='''def FourteenAncestorRows (q p : Nat) : Prop :=
  (q = 14 ∧ (p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 5 ∨ p = 10)) ∨
  (q = 15 ∧ (p = 0 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5)) ∨
  (q = 16 ∧ (p = 5 ∨ p = 6 ∨ p = 7))

private theorem normal_ancestor_values (q p u : Nat)
    (h : FourteenNextValues q u) (he : u = p + 4) : FourteenAncestorRows q p := by
  unfold FourteenNextValues at h
  unfold FourteenAncestorRows
  omega

'''
header=prefix+':\n    ('+conclusion+') ∧\n    32 ≤ V ∧ 34 ≤ L ∧ FourteenAncestorRows (Q U L 29) (P 30)'
application=oldname+' '+' '.join(interface['argument_names'])
proof=''' := by
  have previous := '''+application+'''
  refine ⟨previous,?_⟩
  obtain ⟨_p25,v31,_l33,_p28,_p29,_match29,_ul,_tl,_rl,values,ports⟩ := previous
  rcases ports with normal | upper
  · obtain ⟨v32,l34,_pSmall,uExact,_backZero,_nextMatch⟩ := normal
    exact ⟨v32,l34,normal_ancestor_values (Q U L 29) (P 30) (U 30) values uExact⟩
  · obtain ⟨q14,p10,_u5,_a9,_alpha0,_beta1,_delta1,lowZero,_backOne⟩ := upper
    have notEdge : V ≠ 31 := by
      intro edge
      rw [edge] at hGrowA
      omega
    have room : 32 ≤ V := by omega
    refine ⟨room,by omega,?_⟩
    exact Or.inl ⟨q14,Or.inr (Or.inr (Or.inr (Or.inr p10)))⟩
'''
source='''import NormalOneFourteenExit
namespace P196.Research.NormalOneFourteenCompletePorts
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.NormalOneFourteenExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''+definition+header+proof+'\n#print axioms '+newname+'\nend P196.Research.NormalOneFourteenCompletePorts\n'
rows='((Q U L 29 = 14 ∧ (P 30 = 0 ∨ P 30 = 1 ∨ P 30 = 2 ∨ P 30 = 5 ∨ P 30 = 10)) ∨ (Q U L 29 = 15 ∧ (P 30 = 0 ∨ P 30 = 2 ∨ P 30 = 3 ∨ P 30 = 4 ∨ P 30 = 5)) ∨ (Q U L 29 = 16 ∧ (P 30 = 5 ∨ P 30 = 6 ∨ P 30 = 7)))'
literal=literal_prefix+':\n    ('+literal_conclusion+') ∧\n    32 ≤ V ∧ 34 ≤ L ∧ '+rows
audit='''import NormalOneFourteenCompletePorts
namespace P196.Research.NormalOneFourteenCompletePortsAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NormalOneFourteenCompletePorts
set_option autoImplicit false
set_option Elab.async false

'''+literal+' :=\n  '+newname+' '+' '.join(interface['argument_names'])+'\n\n#print axioms literal_'+newname+'\nend P196.Research.NormalOneFourteenCompletePortsAudit\n'
(B/'NormalOneFourteenCompletePorts.lean').write_text(source);(B/'NormalOneFourteenCompletePortsAudit.lean').write_text(audit)
(B/'PUBLIC_INTERFACES.json').write_text(json.dumps({newname:{'header':header,'argument_names':interface['argument_names'],'literal_audit_header':literal}},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());obj=parent/'NormalOneFourteenExit.olean';deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest();(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalOneFourteenExit','NormalOneFourteenCompletePorts').replace("names=['same_zero_matched_fourteen_exit','same_u26_nine_one_fourteen_successor']","names=['"+newname+"']")
(B/'verify_three_stages.py').write_text(driver)
(B/'PARENT_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'parent_commit':'7c3d9177dc2a6e575d5fb53530388795318b8058','parent_source_header':interface['header'],'parent_full_literal_header':interface['literal_audit_header'],'entire_parent_conclusion_retained':True,'arguments_unchanged':interface['argument_names'],'added_hypotheses':0,'new_conclusion':'V>=32,L>=34 in both ordinary and upper-wrap branches; exact correlated Q29/P30 support.','boundary_reason':'An upper-wrap terminal V31 would equate the explicit lowA31zero with growing carry A V =1.'},indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'arguments':len(interface['argument_names']),'dependencies':len(deps)}))
