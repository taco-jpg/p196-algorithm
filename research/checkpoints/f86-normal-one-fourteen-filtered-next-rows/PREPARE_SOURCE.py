import hashlib,json,pathlib,re
B=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/root64-frame-high-exit-next-0001')
rows={
14:[[4,9,9,9,0,1,0],[4,10,0,1,1,0,0],[4,10,0,2,1,0,1],[4,10,1,4,1,1,1],[5,11,2,5,0,0,0],[5,11,2,6,0,0,1],[5,11,3,7,0,1,0],[5,12,4,9,1,0,0],[5,12,4,10,1,0,1],[5,12,5,11,1,1,0],[6,13,6,13,0,0,0],[6,13,6,14,0,0,1],[6,13,7,15,0,1,0],[6,13,7,16,0,1,1],[6,14,8,18,1,0,1],[6,14,9,9,1,1,0],[9,9,9,9,0,1,0]],
15:[[4,9,9,0,0,1,1],[6,14,9,0,1,1,1],[7,15,10,1,0,0,0],[7,15,11,3,0,1,0],[7,15,11,4,0,1,1],[7,16,12,5,1,0,0],[7,16,12,6,1,0,1],[7,16,13,8,1,1,1],[8,17,14,9,0,0,0],[8,17,14,10,0,0,1],[8,17,15,12,1,0,1],[8,18,16,13,1,0,0],[8,18,16,14,1,0,1],[8,18,17,15,1,1,0],[9,9,9,0,0,1,1]],
16:[[9,0,0,2,1,0,1],[9,0,1,3,1,1,0],[9,0,1,4,1,1,1],[10,1,2,5,0,0,0],[10,1,3,7,0,1,0],[10,1,3,8,0,1,1],[10,2,4,9,1,0,0],[10,2,5,11,1,1,0],[10,2,5,12,1,1,1],[11,3,6,13,0,0,0],[11,3,6,14,0,0,1],[11,3,7,16,0,1,1],[11,4,8,17,1,0,0],[11,4,8,18,1,0,1],[11,4,9,9,1,1,0]]}
# Restore the recorded q15/u8/t17 row's exact reflected bits.
rows[15][10]=[8,17,15,12,0,1,1]
def rows_expr(q,u,t,r,z,a,b,c):
    names=[u,t,r,z,a,b,c]
    return '('+' ∨\n  '.join('('+q+' = '+str(m)+' ∧ ('+' ∨\n      '.join('('+' ∧ '.join(n+' = '+str(v) for n,v in zip(names,row))+')' for row in rr)+'))' for m,rr in rows.items())+')'
definition='def FourteenFilteredRows (q u t r z a b c : Nat) : Prop :=\n  '+rows_expr('q','u','t','r','z','a','b','c')+'\n\n'
helpers=(parent/'FrameHighExitNext.lean').read_text().split('private theorem row_bit',1)[1].split('private theorem row_grow',1)[0]
helpers='private theorem row_bit'+helpers
scalar='''private theorem filtered_scalar (q uh th rh u t r z a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hCuts : FourteenCuts q uh th rh)
    (huh : (u + a) / 10 = uh) (hth : (t + b) / 10 = th)
    (hrh : (r + c) / 10 = rh)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hz : z = (r + 1) % 10 + (r + c) % 10)
    (hFilter : ¬ HighExitBad q z) : FourteenFilteredRows q u t r z a b c := by
  have uc : '''+' ∨ '.join('u = '+str(i) for i in range(19))+''' := by
    clear ha hb hc hCuts huh hth hrh ht hr hz hFilter
    omega
  have ac : a = 0 ∨ a = 1 := by
    clear hu hb hc hCuts huh hth hrh ht hr hz hFilter uc
    omega
  have bc : b = 0 ∨ b = 1 := by
    clear hu ha hc hCuts huh hth hrh ht hr hz hFilter uc ac
    omega
  have cc : c = 0 ∨ c = 1 := by
    clear hu ha hb hCuts huh hth hrh ht hr hz hFilter uc ac bc
    omega
  rcases hCuts with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases uc with '''+' | '.join(['rfl']*19)+''' <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r z <;> simp [FourteenFilteredRows,HighExitBad] at huh hth hrh hFilter ⊢

'''
gname='same_fourteen_filtered_next_rows'
gprefix='''theorem same_fourteen_filtered_next_rows
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hi : i + 1 < L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hUl : carry U (i + 1) = 1) (hTl : carry (T U L) (i + 1) = 0)
    (hRl : carry (R U L) (i + 1) = 1)
    (hCuts : FourteenCuts (Q U L i) (carry U (L - (i + 1)))
      (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))))
    (hFilter : ¬ HighExitBad (Q U L i) (Q U L (i + 1)))'''
gargs=['U','L','i','hU','hT','hR','hi','hcU','hcT','hcR','hUl','hTl','hRl','hCuts','hFilter']
gvalues=['(Q U L i)','(U (i + 1))','(T U L (i + 1))','(R U L (i + 1))','(Q U L (i + 1))','(carry U (L - (i + 2)))','(carry (T U L) (L - (i + 2)))','(carry (R U L) (L - (i + 2)))']
gheader=gprefix+' :\n    FourteenFilteredRows '+' '.join(gvalues)
gproof=''' := by
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = carry U (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high U L (i + 1) hU hi).symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = carry (T U L) (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high (T U L) L (i + 1) hT hi).symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = carry (R U L) (L - (i + 1)) := by
    simpa only [Nat.add_assoc] using (row_high (R U L) L (i + 1) hR hi).symm
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 + (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T,hUl,Nat.add_assoc] using row_ng U L (i + 1) hU hi hcU
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 + (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R,hTl,Nat.add_zero,Nat.add_assoc] using row_ng (T U L) L (i + 1) hT hi hcT
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 + (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q,hRl,Nat.add_assoc] using row_ng (R U L) L (i + 1) hR hi hcR
  exact filtered_scalar (Q U L i) (carry U (L - (i + 1)))
    (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) hi)
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _))
    hCuts eu et er emitT emitR emitQ hFilter
'''
def split(h):
    depth=0
    for i,c in enumerate(h):
        if c=='(':depth+=1
        elif c==')':depth-=1
        elif c==':' and depth==0:return h[:i],h[i+1:].strip()
    raise ValueError('Missing public colon')
oldname='same_u26_nine_one_fourteen_future_restrictions';newname='same_u26_nine_one_fourteen_filtered_successor'
old=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())[oldname]
prefix,conclusion=split(old['header']);lp,lc=split(old['literal_audit_header'])
avals=['(Q U L 29)','(U 30)','(T U L 30)','(R U L 30)','(Q U L 30)','(carry U (L - 31))','(carry (T U L) (L - 31))','(carry (R U L) (L - 31))']
aheader=prefix.replace(oldname,newname)+':\n    ('+conclusion+') ∧\n    FourteenFilteredRows '+' '.join(avals)+' ∧\n    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)'
aproof=''' := by
  have previous := '''+oldname+' '+' '.join(old['argument_names'])+'''
  refine ⟨previous,?_⟩
  obtain ⟨⟨older,v32,l34,_ancestorRows⟩,hFilter⟩ := previous
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_match29,ul30,tl30,rl30,_values,ports⟩ := older
  obtain ⟨_v30,_l32,_oldP28,_oldMatch,state28,_oldCases,_oldPorts⟩ :=
    same_u26_nine_u28_one_complete_successor A P U V W L hA hP hU hT hR hQ hB
      hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25
      hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
      hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne
  obtain ⟨rowData,_ul29,_tl29,_rl29,_frame⟩ := same_one_frame_next_rows U L 28
    hU hT hR hQ hB (by omega) hcU hcT hcR hcQ hcB hcC hsmall state28
  have cuts : FourteenCuts (Q U L 29) (carry U (L - 30))
      (carry (T U L) (L - 30)) (carry (R U L) (L - 30)) := by
    have rows : OneNextRows 14 (T U L 29) (R U L 29) (Q U L 29)
        (carry U (L - 30)) (carry (T U L) (L - 30)) (carry (R U L) (L - 30)) := by
      simpa only [hFourteen] using rowData
    unfold OneNextRows at rows
    unfold FourteenCuts
    omega
  refine ⟨same_fourteen_filtered_next_rows U L 29 hU hT hR (by omega)
    hcU hcT hcR ul30 tl30 rl30 cuts hFilter,?_⟩
  intro p10
  rcases ports with normal | upper
  · omega
  · obtain ⟨_q14,_p10,_u5,_a9,_alpha,_beta,delta,_low,_back⟩ := upper
    have low1 : carry A 1 = 0 := by simp only [carry,hA0]
    have not32 : V ≠ 32 := by
      intro edge
      rw [edge] at delta
      change carry A 1 = 1 at delta
      omega
    exact ⟨by omega,by omega⟩
'''
prelude='''open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NormalOneFourteenExit P196.Research.NormalOneFourteenCompletePorts
open P196.Research.UniformOneBoundary P196.Research.NormalMatchedOneSuccessor
open P196.Research.UpperMismatchOneSuccessor
open P196.Research.FrameHighExitNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
'''
source='import FrameHighExitNext\nnamespace P196.Research.NormalOneFourteenFiltered\n'+prelude+'\n'+helpers+definition+scalar+gheader+gproof+'\n'+aheader+aproof+'\n#print axioms '+gname+'\n#print axioms '+newname+'\nend P196.Research.NormalOneFourteenFiltered\n'
cut='((Q U L i = 14 ∧ carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 1 ∧ carry (R U L) (L - (i + 1)) = 0) ∨ (Q U L i = 15 ∧ carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 1 ∧ carry (R U L) (L - (i + 1)) = 1) ∨ (Q U L i = 16 ∧ carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 0 ∧ carry (R U L) (L - (i + 1)) = 0))'
bad='(((Q U L i) = 14 ∧ ((Q U L (i + 1)) = 3 ∨ (Q U L (i + 1)) = 8 ∨ (Q U L (i + 1)) = 12 ∨ (Q U L (i + 1)) = 17)) ∨ ((Q U L i) = 15 ∧ ((Q U L (i + 1)) = 2 ∨ (Q U L (i + 1)) = 7 ∨ (Q U L (i + 1)) = 11 ∨ (Q U L (i + 1)) = 16)) ∨ ((Q U L i) = 16 ∧ ((Q U L (i + 1)) = 1 ∨ (Q U L (i + 1)) = 6 ∨ (Q U L (i + 1)) = 10 ∨ (Q U L (i + 1)) = 15)))'
gliteral=gprefix.replace('theorem '+gname,'theorem literal_'+gname).replace('FourteenCuts (Q U L i) (carry U (L - (i + 1)))\n      (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))',cut).replace('HighExitBad (Q U L i) (Q U L (i + 1))',bad)+' :\n    '+rows_expr(*gvalues)
aliteral=lp.replace(oldname,newname)+':\n    ('+lc+') ∧\n    '+rows_expr(*avals)+' ∧\n    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)'
audit='import NormalOneFourteenFiltered\nnamespace P196.Research.NormalOneFourteenFilteredAudit\n'+prelude+'open P196.Research.NormalOneFourteenFiltered\n\n'+gliteral+' :=\n  '+gname+' '+' '.join(gargs)+'\n\n'+aliteral+' :=\n  '+newname+' '+' '.join(old['argument_names'])+'\n\n#print axioms literal_'+gname+'\n#print axioms literal_'+newname+'\nend P196.Research.NormalOneFourteenFilteredAudit\n'
(B/'NormalOneFourteenFiltered.lean').write_text(source);(B/'NormalOneFourteenFilteredAudit.lean').write_text(audit)
(B/'PUBLIC_INTERFACES.json').write_text(json.dumps({gname:{'header':gheader,'argument_names':gargs,'literal_audit_header':gliteral},newname:{'header':aheader,'argument_names':old['argument_names'],'literal_audit_header':aliteral}},indent=2)+'\n')
(B/'RECORDED_SCALAR_ROWS.json').write_text(json.dumps({'scope':'Recorded necessary scalar rows; universal implication must be checked by Lean; no realizability asserted.','columns':['U30','T30','R30','Q30','Uback31','Tback31','Rback31'],'rows':rows},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());obj=parent/'FrameHighExitNext.olean';deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest();(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('FrameHighExitNext','NormalOneFourteenFiltered').replace("names=['frame_high_exit_next_restrictions','same_u26_nine_one_fourteen_future_restrictions']","names=['"+gname+"','"+newname+"']")
(B/'verify_three_stages.py').write_text(driver)
(B/'PARENT_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'parent_commit':'c887abd432f3cd3122be05236364374c849d5e19','parent_source_header':old['header'],'parent_literal_header':old['literal_audit_header'],'full_parent_conclusion_retained':True,'arguments_unchanged':old['argument_names'],'new_hypotheses':0,'new_rows':{q:len(rr) for q,rr in rows.items()},'upper_width':'P30ten implies V>=33 and L>=35; the newly excluded V32 equates carryA1zero from A0nine with existing reflected carryA(V-31)one.'},indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'generic_arguments':len(gargs),'actual_arguments':len(old['argument_names']),'rows':sum(map(len,rows.values())),'dependencies':len(deps)}))
