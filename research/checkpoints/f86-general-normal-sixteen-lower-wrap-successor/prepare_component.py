import hashlib,json,pathlib,re

root=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-zero-cut-0001')
lower=pathlib.Path('/workspace/scratch/uniform-two-lower-mismatch-0001')
old=(parent/'NormalSixteenZeroCutExclusion.lean').read_text()
interfaces=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())
def fp(b):
    if isinstance(b,str):b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
prefix=old[:old.index('private theorem row_bit')].replace('import NormalSixteenExit','import NormalSixteenZeroCutExclusion').replace('namespace P196.Research.NormalSixteenZeroCutExclusion','namespace P196.Research.NormalSixteenLowerWrapSuccessor')
prefix+='open P196.Research.NormalSixteenZeroCutExclusion\n\n'
copies=[]
for name in ['row_bit','row_high','row_low','row_ng','row_grow','lower_mismatch_scalar']:
    carrier=old if name!='lower_mismatch_scalar' else (lower/'TwoLowerMismatchTransition.lean').read_text()
    m=re.search(r'^private theorem '+name+r'\b[\s\S]*?(?=\n(?:private theorem|theorem|def) )',carrier,re.M)
    assert m,name
    body=m.group(0).rstrip()+'\n'
    copies.append({'name':name,'text':body,'fingerprint':fp(body),'source_commit':'792f55215e8ecda7990b65c5788eae76cb7fb8a4' if name!='lower_mismatch_scalar' else '7ffe1361d8c64f77efda1bc2cc97112f65facb36'})
scalar='''private theorem successor_polarity_support (u t r a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hLower : 2 ≤ u)
    (hU : (u + a) / 10 = 0)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10) :
    u ≤ 9 ∧
    ((t + b) / 10 = 0 → (r + c) / 10 = 1 →
      u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 9) ∧
    ((t + b) / 10 = 1 → (r + c) / 10 = 0 →
      u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 9) := by
  have uaSmall : u + a < 10 := by
    clear ht hr
    omega
  have uBound : u ≤ 9 := by omega
  refine ⟨uBound, ?_⟩
  by_cases uNine : u = 9
  · exact ⟨fun _ _ => Or.inr (Or.inr (Or.inr uNine)),
      fun _ _ => Or.inr (Or.inr (Or.inr uNine))⟩
  have upSmall : u + 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt upSmall, Nat.mod_eq_of_lt uaSmall] at ht
  constructor
  · intro hT hR
    have tbSmall : t + b < 10 := by omega
    have tSmall : t < 10 := by omega
    rw [Nat.mod_eq_of_lt tSmall, Nat.mod_eq_of_lt tbSmall] at hr
    omega
  · intro hT hR
    have tBound : t ≤ 18 := by omega
    have tbMod : (t + b) % 10 = t + b - 10 := by omega
    rw [tbMod] at hr
    by_cases tSmall : t < 10
    · rw [Nat.mod_eq_of_lt tSmall] at hr
      omega
    · have tMod : t % 10 = t - 10 := by omega
      rw [tMod] at hr
      omega

private theorem same_lower_boundary_return
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hV : 31 ≤ V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 = 9) (hA30 : A 30 = 9) (hAl31 : carry A 31 = 1)
    (hAh31 : carry A (V - 31) = 0) (hP30 : P 30 = 2)
    (hU31 : U 31 ≤ 9) :
    carry P 31 = 0 ∧ 3 ≤ U 31 ∧
    ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
     (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
       Matched A V 31 (A 31))) := by
  have pl31 : carry P 31 = 0 := by
    have bit := row_bit P W 30 hP (by omega)
    calc
      carry P 31 = (P 30 + carry P 30) / 10 := row_low P 30
      _ = 0 := by rw [hP30]; exact Nat.div_eq_of_lt (by omega)
  have ue : U 31 = P 31 % 10 + 2 + carry P (W - 31) := by
    have he : nextColumns P W 31 = (P 31 + carry P 31) % 10 +
        (P 30 + carry P (W - 31)) % 10 :=
      row_grow P W 30 hP (by omega) hGrowP
    rw [hPU 31 (by omega), pl31, hP30, Nat.add_zero] at he
    have bit := row_bit P W (W - 31) hP (Nat.sub_le _ _)
    have rem : (2 + carry P (W - 31)) % 10 =
        2 + carry P (W - 31) := Nat.mod_eq_of_lt (by omega)
    rw [rem] at he
    simpa only [Nat.add_assoc] using he
  by_cases edge : V = 31
  · have p0 : P 0 = 10 := by
      have he := folded_emission_overflow A V 0 (by omega) hGrowA
      have al0 : carry A 0 = 0 := rfl
      rw [hAP 0 (by omega), hA0, al0, Nat.sub_zero] at he
      simpa [extended, hGrowA] using he
    have w32 : W = 32 := by omega
    have p31 : P 31 = 10 := by
      have hs := hP.2.2.2.1 31 (by omega)
      simpa only [w32, Nat.reduceSub, p0] using hs
    have pl1 : carry P 1 = 1 := by
      calc
        carry P 1 = (P 0 + carry P 0) / 10 := row_low P 0
        _ = 1 := by
          have pl0 : carry P 0 = 0 := rfl
          rw [p0, pl0]
    have ph31 : carry P (W - 31) = 1 := by
      simpa only [w32, Nat.reduceSub] using pl1
    have u3 : U 31 = 3 := by
      simpa only [p31, ph31, Nat.reduceMod, Nat.reduceAdd] using ue
    exact ⟨pl31, by omega, Or.inl ⟨edge, by omega, u3, p31⟩⟩
  · have room : 31 < V := by omega
    have aSmall : A 31 ≤ 9 := by
      have he : carry A (V - 31) = (A 31 + carry A (V - 32)) / 10 :=
        row_high A V 31 hA room
      rw [hAh31] at he
      omega
    have pe : P 31 = (A 31 + 1) % 10 + 9 := by
      have he : nextColumns A V 31 = (A 31 + carry A 31) % 10 +
          (A 30 + carry A (V - 31)) % 10 :=
        row_grow A V 30 hA room hGrowA
      rw [hAP 31 (by omega), hAl31, hA30, hAh31] at he
      simpa only [Nat.add_zero, Nat.reduceMod] using he
    have ke : carry P (W - 31) = (P 31 + carry P (W - 32)) / 10 :=
      row_high P W 31 hP (by omega)
    obtain ⟨au, pa, low, _high⟩ := lower_mismatch_scalar (A 31) (P 31)
      (carry P (W - 31)) (carry P (W - 32)) (U 31) aSmall
      (row_bit P W (W - 31) hP (Nat.sub_le _ _))
      (row_bit P W (W - 32) hP (Nat.sub_le _ _)) pe ke ue hU31
    have al32 : carry A 32 = 0 := by
      calc
        carry A 32 = (A 31 + carry A 31) / 10 := row_low A 31
        _ = 0 := by rw [hAl31]; exact low
    have matched : Matched A V 31 (A 31) := by
      constructor
      · simp only [hAh31, Nat.mul_zero, Nat.add_zero]
      · simpa only [hAh31] using al32
    have nextRoom := matched_terminal_room A V 31 (A 31) room (by omega) hGrowA matched
    exact ⟨pl31, by omega, Or.inr ⟨by omega, by omega, au, pa, matched⟩⟩

'''
previous=interfaces['same_u26_nine_one_nine_excludes_seventeen']
before,result=previous['header'].rsplit(' :\n',1)
name='same_u26_nine_one_nine_next_lower_return'
appendix='''    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        Matched A V 31 (A 31))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))'''
header=before.replace('same_u26_nine_one_nine_excludes_seventeen',name,1)+' :\n    (\n'+result+') ∧\n'+appendix
args=previous['argument_names']
proof=''' := by
  have current := same_u26_nine_one_nine_excludes_seventeen
    '''+' '.join(args)+'''
  refine ⟨current, ?_⟩
  have rows := current.2
  obtain ⟨_p25, v31, l33, _p28, _p29, _q29, _match29,
    u30, p30, a30, _ah29, _ah30, ah31, al31, t30, uh31,
    ul30, tl30, _rl30, _oldRows⟩ := current.1
  clear current
  have ul31 : carry U 31 = 1 := by
    calc
      carry U 31 = (U 30 + carry U 30) / 10 := row_low U 30
      _ = 1 := by rw [u30, ul30]
  have tl31 : carry (T U L) 31 = 0 := by
    calc
      carry (T U L) 31 = (T U L 30 + carry (T U L) 30) / 10 := row_low (T U L) 30
      _ = 0 := by rw [t30, tl30]
  have eu : (U 31 + carry U (L - 32)) / 10 = 0 := by
    have he : carry U (L - 31) = (U 31 + carry U (L - 32)) / 10 :=
      row_high U L 31 hU (by omega)
    rw [uh31] at he
    exact he.symm
  have et : carry (T U L) (L - 31) =
      (T U L 31 + carry (T U L) (L - 32)) / 10 :=
    row_high (T U L) L 31 hT (by omega)
  have er : carry (R U L) (L - 31) =
      (R U L 31 + carry (R U L) (L - 32)) / 10 :=
    row_high (R U L) L 31 hR (by omega)
  have emitT : T U L 31 = (U 31 + 1) % 10 +
      (U 31 + carry U (L - 32)) % 10 := by
    simpa only [T, ul31] using row_ng U L 31 hU (by omega) hcU
  have emitR : R U L 31 = T U L 31 % 10 +
      (T U L 31 + carry (T U L) (L - 32)) % 10 := by
    simpa only [R, tl31, Nat.add_zero] using row_ng (T U L) L 31 hT (by omega) hcT
  have upperOfZero : ∀ u a : Nat, (u + a) / 10 = 0 → u ≤ 9 := by
    intro u a h
    omega
  have uUpper := upperOfZero (U 31) (carry U (L - 32)) eu
  obtain ⟨pl31, uLower, boundary⟩ := same_lower_boundary_return A P U V W L hA hP
    hWV hLW v31 hGrowA hGrowP hAP hPU hA0 a30 al31 ah31 p30 uUpper
  have support := successor_polarity_support (U 31) (T U L 31) (R U L 31)
    (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))
    (row_bit U L (L - 32) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - 32) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - 32) hR (Nat.sub_le _ _))
    (Nat.le_trans (by decide : (2 : Nat) ≤ 3) uLower) eu emitT emitR
  have noTwo : U 31 ≠ 2 := by
    intro eq
    have bound := uLower
    rw [eq] at bound
    exact (by decide : ¬ ((3 : Nat) ≤ 2)) bound
  have qEighteen : Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9 := by
    intro hq
    rcases rows with first | second
    · obtain ⟨_r, _q, th, rh⟩ := first
      have opts := support.2.1 (et.symm.trans th) (er.symm.trans rh)
      rcases opts with u2 | u3 | u4 | u9
      · exact False.elim (noTwo u2)
      · exact Or.inl u3
      · exact Or.inr (Or.inl u4)
      · exact Or.inr (Or.inr u9)
    · exact False.elim ((by decide : (9 : Nat) ≠ 18) (second.2.1.symm.trans hq))
  have qNine : Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9 := by
    intro hq
    rcases rows with first | second
    · exact False.elim ((by decide : (18 : Nat) ≠ 9) (first.2.1.symm.trans hq))
    · exact support.2.2 (et.symm.trans second.2.2.1) (er.symm.trans second.2.2.2)
  refine ⟨uLower, support.1, pl31, qEighteen, qNine, boundary, ?_⟩
  intro hq
  have noThree : U 31 ≠ 3 := by
    rcases qNine hq with u4 | u5 | u6 | u9
    · exact fun eq => (by decide : (4 : Nat) ≠ 3) (u4.symm.trans eq)
    · exact fun eq => (by decide : (5 : Nat) ≠ 3) (u5.symm.trans eq)
    · exact fun eq => (by decide : (6 : Nat) ≠ 3) (u6.symm.trans eq)
    · exact fun eq => (by decide : (9 : Nat) ≠ 3) (u9.symm.trans eq)
  rcases boundary with edge | interior
  · exact False.elim (noThree edge.2.2.1)
  · exact ⟨interior.1, interior.2.1⟩
'''
source=prefix+'\n'.join(c['text'] for c in copies)+'\n'+scalar+header+proof+'\n#print axioms '+name+'\nend P196.Research.NormalSixteenLowerWrapSuccessor\n'
(root/'NormalSixteenLowerWrapSuccessor.lean').write_text(source)
litbefore,litresult=previous['literal_audit_header'].rsplit(' :\n',1)
litappendix=appendix.replace('Matched A V 31 (A 31)','(A 31 = A 31 + 9 * carry A (V - 31) ∧\n         carry A 32 = carry A (V - 31))')
literal=litbefore.replace('same_u26_nine_one_nine_excludes_seventeen',name,1)+' :\n    (\n'+litresult+') ∧\n'+litappendix
current={name:{'header':header,'argument_names':args,'literal_audit_header':literal}}
audit='import NormalSixteenLowerWrapSuccessor\n\nnamespace P196.Research.NormalSixteenLowerWrapSuccessorAudit\n'+prefix[prefix.index('open DecimalDigits'):]+"open P196.Research.NormalSixteenLowerWrapSuccessor\n\n"
audit+=literal.replace('theorem '+name,'theorem literal_'+name,1)+' :=\n  '+name+' '+' '.join(args)+'\n\n#print axioms literal_'+name+'\nend P196.Research.NormalSixteenLowerWrapSuccessorAudit\n'
(root/'NormalSixteenLowerWrapSuccessorAudit.lean').write_text(audit)
(root/'PUBLIC_INTERFACES.json').write_text(json.dumps(current,indent=2,ensure_ascii=False)+'\n')
(root/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps({'schema':1,'copies':copies},indent=2,ensure_ascii=False)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(parent/'NormalSixteenZeroCutExclusion.olean')]='ce8eb91ef1042eb91eb9866cb77aceede2ec3559223403541ebddda2c9e12ad7'
(root/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalSixteenZeroCutExclusion','NormalSixteenLowerWrapSuccessor').replace("names=['same_two_twelve_zero_back_impossible','same_u26_nine_one_nine_excludes_seventeen']","names=['same_u26_nine_one_nine_next_lower_return']")
(root/'verify_three_stages.py').write_text(driver)
(root/'PARENT_BOUNDARY_AND_NOVELTY.json').write_text(json.dumps({'schema':1,'parent_commit':'792f55215e8ecda7990b65c5788eae76cb7fb8a4','parent_readback':'5a4f51c1c203f4199b9c6269590bfe56a4d308b1','complete_parent_source_conclusion_preserved':True,'complete_parent_expanded_literal_conclusion_preserved':True,'ordered_arguments':args,'new_public_arguments':0,'new_width_assumptions':0,'new_future_guard_assumptions':0,'existing_scalar_reused_from':'7ffe1361d8c64f77efda1bc2cc97112f65facb36','existing_full_lower_endpoint_not_applied':'Its RunFrame is incompatible with U30=12 and lowQ30=1. Only its exact private lower_mismatch_scalar is reused.','boundary_included':'V=31 gives L=33,U31=3,P31=10; V=32 is excluded by the existing matched_terminal_room theorem.','interior':'V>=33,L>=35,A31+3=U31,P31=A31+10,Matched A V31(A31).','conditional_support':{'Q30=18':[3,4,9],'Q30=9':[4,5,6,9]},'Q30=9_implies':'V>=33 and L>=35','no_future_nine_frame_claim':True,'full_original196_consumer_compiled':False,'new_finite_enumerations':0},indent=2)+'\n')
print(json.dumps({'source':fp(source),'audit':fp(audit),'arguments':len(args),'dependencies':len(deps),'copies':len(copies)}))
