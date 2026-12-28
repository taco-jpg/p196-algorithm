import hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002')
provider=pathlib.Path('/workspace/scratch/audit-complementary-future-nine-step-0001')
old=(parent/'NormalSixteenLowerWrapSuccessor.lean').read_text();interfaces=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
prefix=old[:old.index('private theorem row_bit')].replace('import NormalSixteenZeroCutExclusion','import NormalSixteenLowerWrapSuccessor\nimport ComplementaryFutureNineStep').replace('namespace P196.Research.NormalSixteenLowerWrapSuccessor','namespace P196.Research.NormalSixteenComplementaryEntry')
prefix+='open P196.Research.NormalSixteenLowerWrapSuccessor\nopen P196.Research.ComplementaryFutureNineStep\n\n'
copies=[]
for name in ['row_bit','row_high','row_low','row_ng','row_grow']:
 m=re.search(r'^private theorem '+name+r'\b[\s\S]*?(?=\n(?:private theorem|theorem|def) )',old,re.M);assert m
 text=m.group(0).rstrip()+'\n';copies.append({'name':name,'text':text,'fingerprint':fp(text),'source_commit':'366a333c9a8dfec8e3758ccd39ec591064d694cf'})
proofs='''private theorem frame_sixteen_nine_nine_entry
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 33 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hFrame : Frame q L 28) (h29 : q 29 = 16) (h30 : q 30 = 9) (h31 : q 31 = 9) :
    carry q 31 = 1 ∧
    nextColumns q L 31 = (9 + carry q (L - 31)) % 10 ∧
    carry (nextColumns q L) 31 = 0 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) 31 = 1 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change q 28 = 9 ∧ carry q 28 = 0 ∧ carry q (L - 28) = 1 ∧
    B 28 = 9 ∧ carry B 28 = 1 ∧ carry C 28 = 0 at hFrame
  obtain ⟨q28, ql28, qh28, b28, bl28, cl28⟩ := hFrame
  have bitNine : ∀ b : Nat, b ≤ 1 → (9 + b) / 10 = b := by
    intro b hb
    omega
  have modSixteen : ∀ b : Nat, b ≤ 1 → (16 + b) % 10 = 6 + b := by
    intro b hb
    omega
  have sixSmall : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → 6 + a + b < 10 := by
    intro a b ha hb
    omega
  have qh29 : carry q (L - 29) = 1 := by
    have he : carry q (L - 28) = (q 28 + carry q (L - 29)) / 10 :=
      row_high q L 28 hq (by omega)
    rw [qh28, q28, bitNine _ (row_bit q L (L - 29) hq (Nat.sub_le _ _))] at he
    exact he.symm
  have ql29 : carry q 29 = 0 := by rw [row_low q 28, q28, ql28]
  have ql30 : carry q 30 = 1 := by rw [row_low q 29, h29, ql29]
  have ql31 : carry q 31 = 1 := by rw [row_low q 30, h30, ql30]
  have b29 : B 29 = 6 := by
    have he := row_grow q L 28 hq (by omega) hg
    simpa only [B, h29, ql29, q28, qh29] using he
  have bl29 : carry B 29 = 1 := by rw [row_low B 28, b28, bl28]
  have bl30 : carry B 30 = 0 := by rw [row_low B 29, b29, bl29]
  have qb31 := row_bit q L (L - 31) hq (Nat.sub_le _ _)
  have qh30 : carry q (L - 30) = carry q (L - 31) := by
    have he : carry q (L - 30) = (q 30 + carry q (L - 31)) / 10 :=
      row_high q L 30 hq (by omega)
    rw [h30, bitNine _ qb31] at he
    exact he
  have b30 : B 30 = 6 + carry q (L - 31) := by
    have he := row_grow q L 29 hq (by omega) hg
    simp only [h30, ql30, h29, qh30, Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at he
    rw [modSixteen _ qb31] at he
    exact he
  have b31 : B 31 = (9 + carry q (L - 31)) % 10 := by
    have he := row_grow q L 30 hq (by omega) hg
    simpa only [B, h31, ql31, h30, Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] using he
  have bl31 : carry B 31 = 0 := by
    calc
      carry B 31 = (B 30 + carry B 30) / 10 := row_low B 30
      _ = 0 := by
        rw [b30, bl30, Nat.add_zero]
        exact Nat.div_eq_of_lt (sixSmall _ 0 qb31 (by decide))
  have bb31 := row_bit B (L + 1) ((L + 1) - 31) hB (Nat.sub_le _ _)
  have bh30 : carry B ((L + 1) - 30) = 0 := by
    have he : carry B ((L + 1) - 30) =
        (B 30 + carry B ((L + 1) - 31)) / 10 := row_high B (L + 1) 30 hB (by omega)
    rw [b30] at he
    rw [Nat.div_eq_of_lt (sixSmall _ _ qb31 bb31)] at he
    exact he
  have bh29 : carry B ((L + 1) - 29) = 0 := by
    have he : carry B ((L + 1) - 29) =
        (B 29 + carry B ((L + 1) - 30)) / 10 := row_high B (L + 1) 29 hB (by omega)
    simpa only [b29, bh30] using he
  have c28 : C 28 = 9 := by
    have he := row_ng B (L + 1) 28 hB (by omega) hB0
    simpa only [C, b28, bl28, bh29] using he
  have cl29 : carry C 29 = 0 := by rw [row_low C 28, c28, cl28]
  have c29 : C 29 = 13 := by
    have he := row_ng B (L + 1) 29 hB (by omega) hB0
    simpa only [C, b29, bl29, bh30] using he
  have cl30 : carry C 30 = 1 := by rw [row_low C 29, c29, cl29]
  have c30 : C 30 = 12 + 2 * carry q (L - 31) + carry B ((L + 1) - 31) := by
    have he := row_ng B (L + 1) 30 hB (by omega) hB0
    simp only [b30, bl30, Nat.add_zero, Nat.reduceAdd] at he
    have first : 6 + carry q (L - 31) < 10 := by
      simpa only [Nat.add_zero] using sixSmall _ 0 qb31 (by decide)
    rw [Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt (sixSmall _ _ qb31 bb31)] at he
    dsimp only [C]
    omega
  have cl31 : carry C 31 = 1 := by
    rw [row_low C 30, c30, cl30]
    have scalar : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → (12 + 2 * a + b + 1) / 10 = 1 := by
      intro a b ha hb
      omega
    exact scalar _ _ qb31 bb31
  exact ⟨ql31, b31, bl31, cl31⟩

'''
prev=interfaces['same_u26_nine_one_nine_next_lower_return'];before,result=prev['header'].rsplit(' :\n',1)
name='same_u26_nine_one_nine_complementary_entry'
appendix='''    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))'''
header=before.replace('same_u26_nine_one_nine_next_lower_return',name,1)+' :\n    (\n'+result+') ∧\n'+appendix
args=prev['argument_names'];proof=''' := by
  have current := same_u26_nine_one_nine_next_lower_return
    '''+' '.join(args)+'''
  refine ⟨current, ?_⟩
  intro q30nine q31nine
  obtain ⟨_lower, _upper, _pl, _qe, _qn, _boundary, room⟩ := current.2
  have l35 := (room q30nine).2
  clear current
  obtain ⟨_v30, _l32, _p28, _al29, state28, _ancestors, _ports⟩ :=
    same_u26_nine_u28_one_complete_successor
      '''+' '.join(args[:-1])+'''
  have frame28 : Frame (Q U L) L 28 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, frame⟩ := state28
    exact frame
  have normal := same_u26_nine_one_nine_forces_twelve
    '''+' '.join(args)+'''
  have q2916 := normal.2.2.2.2.2.1
  clear normal
  have entry := frame_sixteen_nine_nine_entry (Q U L) L hQ hB (by omega) hcQ hcB
    frame28 q2916 q30nine q31nine
  have propagated := future_nine_step_with_polarity (Q U L) L 31 (carry (Q U L) (L - 31))
    hQ hB (by omega) hcQ hcB hcC hsmall
    (row_bit (Q U L) L (L - 31) hQ (Nat.sub_le _ _)) q31nine entry.1 rfl
    entry.2.1 entry.2.2.1 (fun _ => entry.2.2.2)
  exact ⟨entry.1, entry.2.1, entry.2.2.1, entry.2.2.2, propagated⟩
'''
source=prefix+'\n'.join(c['text'] for c in copies)+'\n'+proofs+header+proof+'\n#print axioms '+name+'\nend P196.Research.NormalSixteenComplementaryEntry\n'
(root/'NormalSixteenComplementaryEntry.lean').write_text(source)
lb,lr=prev['literal_audit_header'].rsplit(' :\n',1);literal=lb.replace('same_u26_nine_one_nine_next_lower_return',name,1)+' :\n    (\n'+lr+') ∧\n'+appendix
current={name:{'header':header,'argument_names':args,'literal_audit_header':literal}}
audit='import NormalSixteenComplementaryEntry\n\nnamespace P196.Research.NormalSixteenComplementaryEntryAudit\n'+prefix[prefix.index('open DecimalDigits'):]+"open P196.Research.NormalSixteenComplementaryEntry\n\n"+literal.replace('theorem '+name,'theorem literal_'+name,1)+' :=\n  '+name+' '+' '.join(args)+'\n\n#print axioms literal_'+name+'\nend P196.Research.NormalSixteenComplementaryEntryAudit\n'
(root/'NormalSixteenComplementaryEntryAudit.lean').write_text(audit)
(root/'PUBLIC_INTERFACES.json').write_text(json.dumps(current,indent=2,ensure_ascii=False)+'\n')
(root/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps({'schema':1,'copies':copies},indent=2,ensure_ascii=False)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(parent/'NormalSixteenLowerWrapSuccessor.olean')]='edae8e36a63d66fb069ebfa3b3844f5faa7cb4e04e2608f450f203316bbb60ca';deps[str(provider/'ComplementaryFutureNineStep.olean')]='028faa7c6e0e07464fb7a9b8a4159a6a621649e686ae73a86477744099f595f8'
(root/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalSixteenLowerWrapSuccessor','NormalSixteenComplementaryEntry').replace("names=['same_u26_nine_one_nine_next_lower_return']","names=['same_u26_nine_one_nine_complementary_entry']")
(root/'verify_three_stages.py').write_text(driver)
(root/'PARENT_BOUNDARY_AND_NOVELTY.json').write_text(json.dumps({'schema':1,'parent_commit':'366a333c9a8dfec8e3758ccd39ec591064d694cf','parent_readback':'1633cc41db14250caeaee393cc7253caebb41400','complete_parent_source_conclusion_preserved':True,'complete_parent_expanded_literal_conclusion_preserved':True,'ordered_arguments':args,'new_public_arguments':0,'new_width_assumptions':0,'new_future_guard_assumptions':0,'reused_generic':{'commit':'4cf1e3b87c67799296ea9a8a637039921e2d8a66','root':'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-u26-one-complementary-nine31-20261225','source':'future_step/ComplementaryFutureNineStep.lean','readback':'2d52be14e174677697c642719c1461b96b79b17c','endpoint':'future_nine_step_with_polarity','object_sha256':deps[str(provider/'ComplementaryFutureNineStep.olean')]},'new_entry_only':'Actual normal-Q16 SAME history and conditional Q30=9,Q31=9 derive the exact complementary future entry; the existing generic proof is imported unchanged.','lowQ31':1,'lowB31':0,'lowC31':1,'future_nine_preservation_conditional':True,'full_original196_consumer_compiled':False,'saved_new_finite_exploration':'NEW_FUTURE_PORTS.json is DATA-only and is not asserted as a Lean theorem or rerun.'},indent=2)+'\n')
print(json.dumps({'source':fp(source),'audit':fp(audit),'arguments':len(args),'dependencies':len(deps),'copies':len(copies)}))
