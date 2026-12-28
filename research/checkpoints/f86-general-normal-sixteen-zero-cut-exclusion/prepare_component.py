import hashlib,json,pathlib,re

root=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-exit-0002')
old=(parent/'NormalSixteenExit.lean').read_text()
interfaces=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())
def fp(b):
    if isinstance(b,str):b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
prefix=old[:old.index('def SixteenExitRows')].replace('import UniformOneBoundary','import NormalSixteenExit').replace('namespace P196.Research.NormalSixteenExit','namespace P196.Research.NormalSixteenZeroCutExclusion')
prefix+='open P196.Research.NormalSixteenExit\n\n'
copies=[]
for name in ['row_bit','row_high','row_low','row_ng','row_grow']:
    m=re.search(r'^private theorem '+name+r'\b[\s\S]*?(?=\n(?:private theorem|theorem|def) )',old,re.M)
    assert m
    body=m.group(0).rstrip()+'\n'
    copies.append({'name':name,'text':body,'fingerprint':fp(body)})
scalar='''private theorem zero_back_two_scalar (u t r a b c : Nat)
    (hu : 2 ≤ u) (hU : (u + a) / 10 = 0)
    (hT : (t + b) / 10 = 0) (hR : (r + c) / 10 = 0)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10) : False := by
  have u9 : u ≤ 9 := by
    clear hT hR ht hr
    omega
  have uaSmall : u + a < 10 := by
    clear hT hR ht hr
    omega
  have tbSmall : t + b < 10 := by
    clear hU hR ht hr
    omega
  have tSmall : t < 10 := by omega
  have r9 : r ≤ 9 := by
    clear hU hT ht hr
    omega
  rw [Nat.mod_eq_of_lt uaSmall] at ht
  rw [Nat.mod_eq_of_lt tSmall, Nat.mod_eq_of_lt tbSmall] at hr
  by_cases uIsNine : u = 9
  · have a0 : a = 0 := by omega
    have t9 : t = 9 := by simpa only [uIsNine, a0] using ht
    omega
  · have uNextSmall : u + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt uNextSmall] at ht
    omega

'''
generic_header='''theorem same_two_twelve_zero_back_impossible
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hLW : L = W + 1) (hi : i + 1 < W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hPi : P i = 2) (hUi : U i = 12) (hTi : T U L i = 4)
    (hUh : carry U (L - (i + 1)) = 0)
    (hTh : carry (T U L) (L - (i + 1)) = 0)
    (hRh : carry (R U L) (L - (i + 1)) = 0) :
    False'''
generic_proof=''' := by
  have plNext : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have uLower : 2 ≤ U (i + 1) := by
    have he := row_grow P W i hP hi hGrowP
    rw [hPU (i + 1) (by omega), hPi, plNext, Nat.add_zero] at he
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have hmod : (2 + carry P (W - (i + 1))) % 10 =
        2 + carry P (W - (i + 1)) := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at he
    omega
  have ulNext : carry U (i + 1) = 1 := by
    have bit := row_bit U L i hU (by omega)
    rw [row_low U i, hUi]
    omega
  have tlNext : carry (T U L) (i + 1) = 0 := by
    have bit := row_bit (T U L) L i hT (by omega)
    rw [row_low (T U L) i, hTi]
    omega
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 :=
      row_high U L (i + 1) hU (by omega)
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
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using
      row_ng (T U L) L (i + 1) hT (by omega) hT0
  exact zero_back_two_scalar (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2)))
    (carry (R U L) (L - (i + 2))) uLower eu et er emitT emitR

'''
previous=interfaces['same_u26_nine_one_nine_forces_twelve']
before,result=previous['header'].rsplit(' :\n',1)
new_name='same_u26_nine_one_nine_excludes_seventeen'
appendix='''    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))'''
actual_header=before.replace('same_u26_nine_one_nine_forces_twelve',new_name,1)+' :\n    (\n'+result+') ∧\n'+appendix
args=previous['argument_names']
actual_proof=''' := by
  have current := same_u26_nine_one_nine_forces_twelve
    '''+' '.join(args)+'''
  refine ⟨current, ?_⟩
  obtain ⟨_p25, v31, _l33, _p28, _p29, _q29, _match29,
    u30, p30, _a30, _ah29, _ah30, _ah31, _al31, t30, uh31,
    _ul30, _tl30, _rl30, rows⟩ := current
  rcases rows with first | second | third
  · obtain ⟨_r8, _q17, th31, rh31⟩ := first
    exact False.elim (same_two_twelve_zero_back_impossible P U W L 30
      hP hU hT hR hLW (by omega) hGrowP hPU hcU hcT
      p30 u30 t30 uh31 th31 rh31)
  · exact Or.inl second
  · exact Or.inr third
'''
source=prefix+'\n'.join(c['text'] for c in copies)+'\n'+scalar+generic_header+generic_proof+actual_header+actual_proof+'\n#print axioms same_two_twelve_zero_back_impossible\n#print axioms '+new_name+'\nend P196.Research.NormalSixteenZeroCutExclusion\n'
(root/'NormalSixteenZeroCutExclusion.lean').write_text(source)
generic_args=['P','U','W','L','i','hP','hU','hT','hR','hLW','hi','hGrowP','hPU','hU0','hT0','hPi','hUi','hTi','hUh','hTh','hRh']
literal_before,literal_result=previous['literal_audit_header'].rsplit(' :\n',1)
actual_literal=literal_before.replace('same_u26_nine_one_nine_forces_twelve',new_name,1)+' :\n    (\n'+literal_result+') ∧\n'+appendix
current={'same_two_twelve_zero_back_impossible':{'header':generic_header,'argument_names':generic_args,'literal_audit_header':generic_header},new_name:{'header':actual_header,'argument_names':args,'literal_audit_header':actual_literal}}
audit='import NormalSixteenZeroCutExclusion\n\nnamespace P196.Research.NormalSixteenZeroCutExclusionAudit\n'+prefix[prefix.index('open DecimalDigits'):].replace('open P196.Research.NormalSixteenExit','open P196.Research.NormalSixteenExit P196.Research.NormalSixteenZeroCutExclusion')
for name,d in current.items():
    audit+=d['literal_audit_header'].replace('theorem '+name,'theorem literal_'+name,1)+' :=\n  '+name+' '+' '.join(d['argument_names'])+'\n\n#print axioms literal_'+name+'\n\n'
audit+='end P196.Research.NormalSixteenZeroCutExclusionAudit\n'
(root/'NormalSixteenZeroCutExclusionAudit.lean').write_text(audit)
(root/'PUBLIC_INTERFACES.json').write_text(json.dumps(current,indent=2,ensure_ascii=False)+'\n')
(root/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps({'schema':1,'parent_commit':'fcd97c87a7e422c45dd3076fcda5457aaaf90b55','copies':copies},indent=2,ensure_ascii=False)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text())
deps[str(parent/'NormalSixteenExit.olean')]='17956175fe4cfd45f844183a0e14aa08daabc062bb93add704c40ba13a690aec'
(root/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalSixteenExit','NormalSixteenZeroCutExclusion').replace("names=['same_normal_sixteen_exit','same_u26_nine_one_nine_forces_twelve']","names=['same_two_twelve_zero_back_impossible','same_u26_nine_one_nine_excludes_seventeen']")
(root/'verify_three_stages.py').write_text(driver)
(root/'PARENT_BOUNDARY_AND_NOVELTY.json').write_text(json.dumps({'schema':1,'parent_commit':'fcd97c87a7e422c45dd3076fcda5457aaaf90b55','parent_readback':'462b5a01893890442445d543fd44fdc35baa2e54','complete_parent_conclusion_preserved':True,'original49_plus_two_arguments_unchanged':args,'new_public_arguments':0,'new_width_assumptions':0,'new_future_guard_assumptions':0,'retained_rows':[[8,18,0,1],[9,9,1,0]],'excluded_row':[8,17,0,0],'existing_lower_theorem':'same_two_lower_mismatch_returns_match','existing_lower_commit':'7ffe1361d8c64f77efda1bc2cc97112f65facb36','non_applicability':'The existing lower theorem requires RunFrame with U_i=9 and low Q_i=0; the current state has U30=12 and low Q30=1. No such frame is assumed or reconstructed.','new_mechanism':'The SAME growing P emission gives U31>=2. Three zero reflected cuts and the actual low U/T carries then contradict the next T/R emissions. No extra A31 room is used.','full_original196_consumer_compiled':False},indent=2)+'\n')
print(json.dumps({'source':fp(source),'audit':fp(audit),'arguments':{k:len(v['argument_names']) for k,v in current.items()},'dependencies':len(deps)}))
