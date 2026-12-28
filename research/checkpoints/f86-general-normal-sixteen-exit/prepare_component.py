import ast, hashlib, json, pathlib, re

root=pathlib.Path(__file__).resolve().parent
normal=pathlib.Path('/workspace/scratch/root64-normal-matched-one-successor')
boundary=pathlib.Path('/workspace/scratch/root64-uniform-one-boundary')
entry=pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean').read_text()
normal_source=(normal/'NormalMatchedOneSuccessor.lean').read_text()
helpers=normal_source[normal_source.index('private theorem row_bit'):normal_source.index('private theorem one_next_rows_scalar')]
prefix='''import UniformOneBoundary

namespace P196.Research.NormalSixteenExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def SixteenExitRows (r q b c : Nat) : Prop :=
  (r = 8 ∧ q = 17 ∧ b = 0 ∧ c = 0) ∨
  (r = 8 ∧ q = 18 ∧ b = 0 ∧ c = 1) ∨
  (r = 9 ∧ q = 9 ∧ b = 1 ∧ c = 0)

'''
scalars='''private theorem sixteen_next_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 0)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10) :
    10 ≤ u ∧ u ≤ 12 ∧ (u = 12 → t = 4 ∧ a = 0 ∧ SixteenExitRows r q b c) := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨
      u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
    clear hb hc hth hrh ht hr hq
    omega
  have ac : a = 0 ∨ a = 1 := by
    clear hu hb hc huh hth hrh ht hr hq uc
    omega
  have bc : b = 0 ∨ b = 1 := by
    clear hu ha hc huh hth hrh ht hr hq uc ac
    omega
  have cc : c = 0 ∨ c = 1 := by
    clear hu ha hb huh hth hrh ht hr hq uc ac bc
    omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [SixteenExitRows]

private theorem sixteen_ancestor_scalar (base a low alpha beta delta p u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hp : p ≤ 9)
    (hBase : base = 3 ∨ base = 5) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer base a low alpha beta delta p)
    (hU : u = (p + 1) % 10 + 9) (hulo : 10 ≤ u) (huhi : u ≤ 12) :
    base = 3 ∧ u = 12 ∧ p = 2 ∧ a = 9 ∧ alpha = 1 ∧
      beta = 0 ∧ delta = 0 ∧ low = 1 := by
  have lower : 9 * beta ≤ a := by
    clear hp hBase hTransfer hU hulo huhi
    omega
  have pSmall : p ≤ 2 := by
    clear ha hd hBase hBack hTransfer lower
    omega
  rcases hTransfer with normal | lowerWrap | upperWrap
  · have balance := normal.1
    omega
  · obtain ⟨a9, alpha1, beta0, delta0, low1, pbase⟩ := lowerWrap
    have base3 : base = 3 := by omega
    have p2 : p = 2 := by omega
    have u12 : u = 12 := by simpa only [p2] using hU
    exact ⟨base3, u12, p2, a9, alpha1, beta0, delta0, low1⟩
  · have impossible := upperWrap.2.2.2.2.2
    omega

'''
generic_header='''theorem same_normal_sixteen_exit
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0)
    (hA0 : A 0 ≤ 9) (hBase : base = 3 ∨ base = 5)
    (hMatch : Matched A V i base)
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1)
    (hPh : carry P (W - (i + 1)) = 0)
    (hUi : U i = 9) (hTi : T U L i = 9) (hRi : R U L i = 18)
    (_hQi : Q U L i = 16)
    (hUl : carry U i = 0) (hTl : carry (T U L) i = 0)
    (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 0)
    (hRh : carry (R U L) (L - (i + 1)) = 0) :
    i + 1 < V ∧ base = 3 ∧ U (i + 1) = 12 ∧ P (i + 1) = 2 ∧ A (i + 1) = 9 ∧
    carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
    carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1 ∧
    T U L (i + 1) = 4 ∧ carry U (L - (i + 2)) = 0 ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 1 ∧
    SixteenExitRows (R U L (i + 1)) (Q U L (i + 1))
      (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))'''
generic_body=''' := by
  have room := matched_terminal_room A V i base hi hA0 hGrowA hMatch
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, hUi, hUl]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, hTi, hTl]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i, hRi, hRl]
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 := row_high U L (i + 1) hU (by omega)
    rw [hUh] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 0 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [hTh] at he
    exact he.symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 0 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [hRh] at he
    exact he.symm
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  obtain ⟨ulo, uhi, refineT⟩ := sixteen_next_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) (by omega))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ
  have transfer := same_matched_ancestor_transfer A P V i base hA room hGrowA hAP
    (by omega) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA room
  have backP : 0 = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    have he := row_high P W (i + 1) hP (by omega)
    rw [hPh] at he
    exact he
  have pSmall : P (i + 1) ≤ 9 := by omega
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, hPl, hPh] at he
    exact he
  obtain ⟨base3, u12, p2, a9, alpha1, beta0, delta0, low1⟩ := sixteen_ancestor_scalar
    base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
    (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) (U (i + 1))
    (hA.2.2.1 (i + 1) room) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    pSmall hBase backA transfer emitU ulo uhi
  obtain ⟨t4, uh0, rows⟩ := refineT u12
  exact ⟨room, base3, u12, p2, a9, alpha1, beta0, delta0, low1,
    t4, uh0, ulNext, tlNext, rlNext, rows⟩
'''
old_header='theorem same_u26_nine_enters_uniform_phase'+entry.split('theorem same_u26_nine_enters_uniform_phase',1)[1].split(' := by',1)[0]
entry_args=[a for g in re.findall(r'\(([A-Za-z_][A-Za-z0-9_]*(?: [A-Za-z_][A-Za-z0-9_]*)*) :',old_header) for a in g.split()]
assert len(entry_args)==49
actual_header=old_header.rsplit(' :\n',1)[0].replace('same_u26_nine_enters_uniform_phase','same_u26_nine_one_nine_forces_twelve',1).replace('(hU26 : U 26 = 9)','(hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9)',1)+''' :
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    Matched A V 29 3 ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    SixteenExitRows (R U L 30) (Q U L 30)
      (carry (T U L) (L - 31)) (carry (R U L) (L - 31))'''
actual_body=''' := by
  obtain ⟨v30, l32, p28, _, state28, _, ports29⟩ :=
    same_u26_nine_u28_one_complete_successor '''+' '.join(entry_args)+''' hOne
  have normal : P 29 = 9 ∧ Q U L 29 = 16 ∧ carry A 30 = carry A (V - 29) ∧
      ((P 25 = 2 ∧ A 29 = 5 + 9 * carry A (V - 29)) ∨
       (P 25 = 11 ∧ A 29 = 3 + 9 * carry A (V - 29))) := by
    rcases ports29 with h | h | h
    · exact h.2
    · exact False.elim ((by decide : (9 : Nat) ≠ 13) (hNine.symm.trans h.2.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 14) (hNine.symm.trans h.2.1))
  obtain ⟨p29, q29, al30, cases29⟩ := normal
  obtain ⟨rows29, ul29, tl29, rl29, _⟩ := same_one_frame_next_rows U L 28 hU hT hR hQ hB
    (by omega) hcU hcT hcR hcQ hcB hcC hsmall state28
  have chosen29 : T U L 29 = 9 ∧ R U L 29 = 18 ∧ Q U L 29 = 16 ∧
      carry U (L - 30) = 1 ∧ carry (T U L) (L - 30) = 0 ∧
      carry (R U L) (L - 30) = 0 := by
    rcases rows29 with h | h | h | h | h | h
    · exact h.2
    · exact False.elim ((by decide : (9 : Nat) ≠ 12) (hNine.symm.trans h.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 13) (hNine.symm.trans h.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 14) (hNine.symm.trans h.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 14) (hNine.symm.trans h.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 14) (hNine.symm.trans h.1))
  obtain ⟨t29, r29, _, uh30, th30, rh30⟩ := chosen29
  clear ports29 rows29 state28
  have p27 : P 27 = 11 :=
    (same_u26_nine_enters_uniform_phase '''+' '.join(entry_args)+''').2.2.1
  have pl28 : carry P 28 = 1 := by
    have bit := row_bit P W 27 hP (by omega)
    rw [row_low P 27, p27]
    omega
  have pl29 : carry P 29 = 1 := by rw [row_low P 28, p28, pl28]
  have pl30 : carry P 30 = 1 := by rw [row_low P 29, p29, pl29]
  have ph29 : carry P (W - 29) = 0 := by
    have bit := row_bit P W (W - 29) hP (Nat.sub_le _ _)
    have he : U 29 = (P 29 + carry P 29) % 10 +
        (P 28 + carry P (W - 29)) % 10 := by
      have e := row_grow P W 28 hP (by omega) hGrowP
      rw [hPU 29 (by omega)] at e
      exact e
    rw [hNine, p29, pl29, p28] at he
    omega
  have ph30 : carry P (W - 30) = 0 := by
    have bit := row_bit P W (W - 30) hP (Nat.sub_le _ _)
    have he : carry P (W - 29) = (P 29 + carry P (W - 30)) / 10 := row_high P W 29 hP (by omega)
    rw [ph29, p29] at he
    omega
  have a0 : A 0 ≤ 9 := by simpa only [hA0] using (Nat.le_refl 9)
  rcases cases29 with ⟨p25two, a5⟩ | ⟨p25eleven, a3⟩
  · have match29 : Matched A V 29 5 := ⟨a5, al30⟩
    have impossible := same_normal_sixteen_exit A P U V W L 29 5 hA hP hU hT hR
      hWV hLW (by omega) hGrowA hGrowP hAP hPU hcU hcT hcR a0 (Or.inr rfl)
      match29 p29 pl30 ph30 hNine t29 r29 q29 ul29 tl29 rl29 uh30 th30 rh30
    exact False.elim ((by decide : (5 : Nat) ≠ 3) impossible.2.1)
  · have match29 : Matched A V 29 3 := ⟨a3, al30⟩
    obtain ⟨room, _, u12, p2, a9, alpha1, beta0, delta0, low1,
        t4, uh0, ul0, tl0, rl1, rows⟩ := same_normal_sixteen_exit A P U V W L 29 3 hA hP hU hT hR
      hWV hLW (by omega) hGrowA hGrowP hAP hPU hcU hcT hcR a0 (Or.inl rfl)
      match29 p29 pl30 ph30 hNine t29 r29 q29 ul29 tl29 rl29 uh30 th30 rh30
    exact ⟨p25eleven, by omega, by omega, p28, p29, q29, match29,
      u12, p2, a9, alpha1, beta0, delta0, low1, t4, uh0, ul0, tl0, rl1, rows⟩
'''
headers=[generic_header,actual_header]
source=prefix+helpers+scalars+generic_header+generic_body+'\n'+actual_header+actual_body+'\n'+''.join('#print axioms '+h.split()[1]+'\n' for h in headers)+'end P196.Research.NormalSixteenExit\n'
def expand(header):
    h=header
    for i,b in [('i','base'),('29','3')]:
        h=h.replace('Matched A V '+i+' '+b,'(A '+i+' = '+b+' + 9 * carry A (V - '+i+') ∧ carry A ('+i+' + 1) = carry A (V - '+i+'))')
    for idx,nxt in [('(i + 1)','(i + 2)'),('30','31')]:
        args='(R U L '+idx+') (Q U L '+idx+')\n      (carry (T U L) (L - '+nxt+')) (carry (R U L) (L - '+nxt+'))'
        r='R U L '+idx;q='Q U L '+idx;b='carry (T U L) (L - '+nxt+')';c='carry (R U L) (L - '+nxt+')'
        rows='(('+r+' = 8 ∧ '+q+' = 17 ∧ '+b+' = 0 ∧ '+c+' = 0) ∨\n     ('+r+' = 8 ∧ '+q+' = 18 ∧ '+b+' = 0 ∧ '+c+' = 1) ∨\n     ('+r+' = 9 ∧ '+q+' = 9 ∧ '+b+' = 1 ∧ '+c+' = 0))'
        h=h.replace('SixteenExitRows '+args,rows)
    assert 'Matched A' not in h and 'SixteenExitRows ' not in h
    return h
audit='''import NormalSixteenExit
namespace P196.Research.NormalSixteenExitAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NormalSixteenExit
set_option autoImplicit false
set_option Elab.async false
'''
interfaces={}
for h in headers:
    name=h.split()[1];args=[a for g in re.findall(r'\(([A-Za-z_][A-Za-z0-9_]*(?: [A-Za-z_][A-Za-z0-9_]*)*) :',h) for a in g.split()]
    interfaces[name]={'header':h,'argument_names':args,'literal_audit_header':expand(h)}
    audit+='\n'+expand(h).replace('theorem '+name,'theorem literal_'+name,1)+' :=\n  '+name+' '+' '.join(args)+'\n\n#print axioms literal_'+name+'\n'
audit+='end P196.Research.NormalSixteenExitAudit\n'
assert interfaces['same_u26_nine_one_nine_forces_twelve']['argument_names'][:-2]==entry_args
assert len(interfaces['same_u26_nine_one_nine_forces_twelve']['argument_names'])==51
def write(name,content):
    with (root/name).open('x') as f:f.write(content)
write('NormalSixteenExit.lean',source);write('NormalSixteenExitAudit.lean',audit)
write('PUBLIC_INTERFACES.json',json.dumps(interfaces,ensure_ascii=False,indent=2)+'\n')
write('ORIGINAL49_INTERFACE_PRESERVATION.json',json.dumps({'schema':1,'original_source':'15ea64a76d9641bc547817268a071e334e83b16a','original_header':old_header,'original_argument_names':entry_args,'current_argument_names':interfaces['same_u26_nine_one_nine_forces_twelve']['argument_names'],'only_added_hypotheses':['hOne : U 28 = 1','hNine : U 29 = 9'],'added_width_assumptions':0,'same_A_P_U_witnesses':True},ensure_ascii=False,indent=2)+'\n')
deps=json.loads((boundary/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(boundary/'UniformOneBoundary.olean')]='11ad1ede48afc573ef19410919727f990d7044c1a5fc646505a11e38aae52e13'
write('INPUT_OBJECT_BINDINGS.json',json.dumps(deps,indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'arguments':{k:len(v['argument_names']) for k,v in interfaces.items()},'dependencies':len(deps),'original49_preserved':True}))
