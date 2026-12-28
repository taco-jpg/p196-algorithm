import hashlib,json,pathlib,re
B=pathlib.Path(__file__).resolve().parent;parent=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-filtered-0001')
oldname='same_u26_nine_one_fourteen_filtered_successor';newname='same_u26_nine_one_fourteen_next_ancestor';gname='same_self_matched_low_zero_successor'
old=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())[oldname]
def split(h):
 depth=0
 for j,c in enumerate(h):
  if c=='(':depth+=1
  elif c==')':depth-=1
  elif c==':' and depth==0:return h[:j],h[j+1:].strip()
 raise ValueError('missing public colon')
prelude='''open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformOneBoundary P196.Research.NormalOneFourteenExit
open P196.Research.NormalOneFourteenCompletePorts P196.Research.FrameHighExitNext
open P196.Research.NormalOneFourteenFiltered
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
'''
s=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-exit-0002/NormalOneFourteenExit.lean').read_text();helpers='private theorem row_bit'+s.split('private theorem row_bit',1)[1].split('def FourteenCuts',1)[0]
scalars='''private theorem normal_transfer_bounds (base a alpha beta p : Nat)
    (ha : a ≤ 18) (hAlpha : alpha ≤ 1) (_hBeta : beta ≤ 1)
    (hLow : beta = (a + alpha) / 10) (he : a + base = p + 9 * beta) :
    base ≤ p ∧ p ≤ base + 9 := by
  omega

private theorem low_zero_next_output_bounds (base p k u : Nat)
    (hBase : base ≤ 7) (hk : k ≤ 1)
    (he : u = p % 10 + (base + k) % 10) : base ≤ u ∧ u ≤ base + 10 := by
  have hm : (base + k) % 10 = base + k := Nat.mod_eq_of_lt (by omega)
  have pm : p % 10 < 10 := Nat.mod_lt _ (by decide)
  rw [hm] at he
  omega

private theorem lower_output (base p k e u : Nat)
    (hBase : base ≤ 7) (heBit : e ≤ 1) (hp : p + 1 = base)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (base + k) % 10) :
    k = 0 ∧ u + 1 = 2 * base := by
  have k0 : k = 0 := by omega
  have pm : p % 10 = p := Nat.mod_eq_of_lt (by omega)
  have bm : (base + k) % 10 = base := by rw [k0,Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
  rw [pm,bm] at hEmit
  exact ⟨k0,by omega⟩

private theorem upper_output (base p k e u : Nat)
    (hBase : base ≤ 7) (heBit : e ≤ 1) (hp : p = base + 10)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (base + k) % 10) :
    k = 1 ∧ u = 2 * base + 1 := by
  have k1 : k = 1 := by omega
  have pm : p % 10 = base := by omega
  have bm : (base + k) % 10 = base + 1 := by rw [k1]; exact Nat.mod_eq_of_lt (by omega)
  rw [pm,bm] at hEmit
  exact ⟨k1,by omega⟩

private theorem upper_room (A : Nat → Nat) (V i : Nat)
    (hA0 : A 0 ≤ 9) (hOne : carry A (V - (i + 2)) = 1) : i + 4 ≤ V := by
  have first : carry A 1 = 0 := by
    change (A 0 + 0) / 10 = 0
    exact Nat.div_eq_of_lt (by omega)
  have notZero : V - (i + 2) ≠ 0 := by
    intro e
    rw [e] at hOne
    change 0 = 1 at hOne
    omega
  have notOne : V - (i + 2) ≠ 1 := by
    intro e
    rw [e,first] at hOne
    omega
  omega

'''
gprefix='''theorem same_self_matched_low_zero_successor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hSmall : P i ≤ 7) (hLow : carry P (i + 1) = 0)
    (hMatch : Matched A V i (P i))'''
gconclusion='''P i ≤ P (i + 1) + 1 ∧ P (i + 1) ≤ P i + 10 ∧
    P i ≤ U (i + 1) ∧ U (i + 1) ≤ P i + 10 ∧
    ((P i ≤ P (i + 1) ∧ P (i + 1) ≤ P i + 9 ∧
      Matched A V (i + 1) (P (i + 1) - P i) ∧ i + 2 < V ∧ i + 4 < L) ∨
     (0 < P i ∧ P (i + 1) + 1 = P i ∧ U (i + 1) + 1 = 2 * P i ∧
      A (i + 1) = 9 ∧ carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
      carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1 ∧
      carry P (W - (i + 1)) = 0) ∨
     (P (i + 1) = P i + 10 ∧ U (i + 1) = 2 * P i + 1 ∧
      A (i + 1) = 9 ∧ carry A (V - i) = 0 ∧ carry A (V - (i + 1)) = 1 ∧
      carry A (V - (i + 2)) = 1 ∧ carry A (i + 2) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ i + 4 ≤ V ∧ i + 6 ≤ L))'''
gheader=gprefix+' :\n    '+gconclusion
gargs=['A','P','U','V','W','L','i','hA','hP','hWV','hLW','hi','hA0','hGrowA','hGrowP','hAP','hPU','hSmall','hLow','hMatch']
gproof=''' := by
  have transfer := same_matched_ancestor_transfer A P V i (P i) hA hi hGrowA hAP (by omega) hMatch
  have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
    have e := row_low A (i + 1)
    rw [hMatch.2] at e
    simpa only [Nat.add_assoc] using e
  have backP : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = P (i + 1) % 10 + (P i + carry P (W - (i + 1))) % 10 := by
    have e := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hLow,Nat.add_zero] at e
    exact e
  have aBound := hA.2.2.1 (i + 1) hi
  have alphaBit := row_bit A V (V - i) hA (Nat.sub_le _ _)
  have betaBit := row_bit A V (V - (i + 1)) hA (Nat.sub_le _ _)
  have eBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  obtain ⟨uLo,uHi⟩ := low_zero_next_output_bounds (P i) (P (i + 1))
    (carry P (W - (i + 1))) (U (i + 1)) hSmall kBit emitU
  rcases transfer with normal | lower | upper
  · obtain ⟨balance,matched⟩ := normal
    obtain ⟨pLo,pHi⟩ := normal_transfer_bounds (P i) (A (i + 1))
      (carry A (V - i)) (carry A (V - (i + 1))) (P (i + 1))
      aBound alphaBit betaBit (matched.symm.trans lowA) balance
    have nextMatch : Matched A V (i + 1) (P (i + 1) - P i) := by
      refine ⟨?_,?_⟩
      · omega
      · simpa only [Nat.add_assoc] using matched
    have room := matched_terminal_room A V (i + 1) (P (i + 1) - P i) hi hA0 hGrowA nextMatch
    exact ⟨by omega,by omega,uLo,uHi,Or.inl ⟨pLo,pHi,nextMatch,by omega,by omega⟩⟩
  · obtain ⟨a9,alpha1,beta0,delta0,low1,pLower⟩ := lower
    obtain ⟨k0,uLower⟩ := lower_output (P i) (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) hSmall eBit pLower backP emitU
    exact ⟨by omega,by omega,uLo,uHi,Or.inr (Or.inl ⟨by omega,pLower,uLower,a9,alpha1,beta0,delta0,low1,k0⟩)⟩
  · obtain ⟨a9,alpha0,beta1,delta1,low0,pUpper⟩ := upper
    obtain ⟨k1,uUpper⟩ := upper_output (P i) (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1)) hSmall eBit pUpper backP emitU
    have room := upper_room A V i hA0 delta1
    exact ⟨by omega,by omega,uLo,uHi,Or.inr (Or.inr ⟨pUpper,uUpper,a9,alpha0,beta1,delta1,low0,k1,room,by omega⟩)⟩
'''
prefix,conclusion=split(old['header']);lp,lc=split(old['literal_audit_header'])
actual_new=re.sub(r'\bi\b','30',gconclusion)
aheader=prefix.replace(oldname,newname)+':\n    ('+conclusion+') ∧\n    (P 30 ≤ 7 → '+actual_new+')'
aproof=''' := by
  have previous := '''+oldname+' '+' '.join(old['argument_names'])+'''
  refine ⟨previous,?_⟩
  intro pSmall
  obtain ⟨⟨⟨older,v32,_l34,_ancestor⟩,_filter⟩,_rows,_upperRoom⟩ := previous
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_match29,_ul,_tl,_rl,_values,ports⟩ := older
  have match30 : Matched A V 30 (P 30) := by
    rcases ports with normal | upper
    · exact normal.2.2.2.2.2
    · omega
  have pl31 : carry P 31 = 0 := by
    have bit := row_bit P W 30 hP (by omega)
    have e : carry P 31 = (P 30 + carry P 30) / 10 := rfl
    exact e.trans (Nat.div_eq_of_lt (by omega))
  exact same_self_matched_low_zero_successor A P U V W L 30 hA hP hWV hLW
    (by omega) (by omega) hGrowA hGrowP hAP hPU pSmall pl31 match30
'''
source='import NormalOneFourteenFiltered\nnamespace P196.Research.NormalOneFourteenNextAncestor\n'+prelude+'\n'+helpers+scalars+gheader+gproof+'\n'+aheader+aproof+'\n#print axioms '+gname+'\n#print axioms '+newname+'\nend P196.Research.NormalOneFourteenNextAncestor\n'
literal_generic=gheader.replace('theorem '+gname,'theorem literal_'+gname).replace('Matched A V i (P i)','(A i = P i + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i))').replace('Matched A V (i + 1) (P (i + 1) - P i)','(A (i + 1) = P (i + 1) - P i + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1)))')
actual_literal=re.sub(r'\bi\b','30',literal_generic.split(' :\n',1)[1])
literal_actual=lp.replace(oldname,newname)+':\n    ('+lc+') ∧\n    (P 30 ≤ 7 → '+actual_literal+')'
audit='import NormalOneFourteenNextAncestor\nnamespace P196.Research.NormalOneFourteenNextAncestorAudit\n'+prelude+'open P196.Research.NormalOneFourteenNextAncestor\n\n'+literal_generic+' :=\n  '+gname+' '+' '.join(gargs)+'\n\n'+literal_actual+' :=\n  '+newname+' '+' '.join(old['argument_names'])+'\n\n#print axioms literal_'+gname+'\n#print axioms literal_'+newname+'\nend P196.Research.NormalOneFourteenNextAncestorAudit\n'
(B/'NormalOneFourteenNextAncestor.lean').write_text(source);(B/'NormalOneFourteenNextAncestorAudit.lean').write_text(audit)
(B/'PUBLIC_INTERFACES.json').write_text(json.dumps({gname:{'header':gheader,'argument_names':gargs,'literal_audit_header':literal_generic},newname:{'header':aheader,'argument_names':old['argument_names'],'literal_audit_header':literal_actual}},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());obj=parent/'NormalOneFourteenFiltered.olean';deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest();(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalOneFourteenFiltered','NormalOneFourteenNextAncestor').replace("names=['same_fourteen_filtered_next_rows','same_u26_nine_one_fourteen_filtered_successor']","names=['"+gname+"','"+newname+"']")
(B/'verify_three_stages.py').write_text(driver)
(B/'PARENT_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'parent_source':str(parent/'NormalOneFourteenFiltered.lean'),'parent_source_sha256':hashlib.sha256((parent/'NormalOneFourteenFiltered.lean').read_bytes()).hexdigest(),'whole_parent_conclusion_preserved':True,'arguments_unchanged':old['argument_names'],'new_actual_premises':0,'generic_20_scope':'Same matched ancestor with base equal to current P, current P<=7 and low P successor carry0. Reuses existing checked matched-transfer and terminal-room APIs.','exploration_qualification':'The two EXPLORATORY files are necessary scalar experiments only, outside the claimed theorem. The currently checked theorem is the exact carry/ancestor partition, not row-realizability or the pending additional upper/lower filters.'},indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'generic_arguments':len(gargs),'actual_arguments':len(old['argument_names']),'dependencies':len(deps)}))
