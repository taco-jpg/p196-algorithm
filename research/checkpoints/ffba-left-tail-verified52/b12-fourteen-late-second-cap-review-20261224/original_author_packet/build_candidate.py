from pathlib import Path
import hashlib, json, re

here=Path(__file__).parent
base=here.parent
raw=(here/'raw_source.lean.txt').read_text()
early=(base/'f14_next_head_by_cases/RootEightThirteenTwelveFourteenNextHead.lean').read_text()
late=(base/'RootEightThirteenTwelveFourteenLateReverse.lean').read_text()
corr=(base/'RootEightThirteenTwelveLateHeadCorrelations.lean').read_text()
old_name='returning_phase10_twelve_one_fourteen_late_reverse'
new_name='returning_phase10_twelve_one_fourteen_late_second'
start=late.index('theorem '+old_name)
end=late.index(' := by\n',start)
old_header=late[start:end]
new_cond='''(F.headD 0=14 → D.tail.headD 0=18 ∧
            (A.tail.headD 0=17 ∨ A.tail.headD 0=18) ∧
            exitCarry T.tail.reverse 1=1 ∧
            (T.tail.headD 0=11 ∨ T.tail.headD 0=12) ∧
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0=4 ∧
            (Q 13).tail.tail.headD 0=8 ∧ B.tail.headD 0=15)'''
header=old_header.replace(old_name,new_name)+' ∧\n          '+new_cond
def final_fields(src,mark):
 i=src.rindex(mark)
 return src[i+len('  exact ⟨'):src.index('⟩',i)]
early_fields=final_fields(early,'  exact ⟨U,a,A')
late_fields=final_fields(late,'  exact ⟨hold,h8,h9')
assert len(early_fields.split(','))==158
assert len(late_fields.split(','))==71
helper='''
private theorem same_cap_fourteen_tail_nine
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12)
    (h14 : F7.headD 0=14) :
    F7.tail.headD 0=9 ∧ exitCarry F7.tail.tail.reverse 0=0 := by
  obtain ⟨'''+early_fields+'''⟩ :=
    returning_phase10_twelve_one_fourteen_next_head
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  exact (hfourteen_next h14).2

private theorem fourteen_late_second_data
    (F E D A T : List Nat) (z : Nat)
    (hD : bounded D) (hA : bounded A) (hT : bounded T)
    (hz : z=5 ∨ z=14) (h14 : F.headD 0=14)
    (h9 : F.tail.headD 0=9) (hFrr : exitCarry F.tail.tail.reverse 0=0)
    (hEr : exitCarry E.tail.reverse 0=0)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hfull : phase8Residual E 0 6=D++[16])
    (hAfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTfull : T=residualImage A 8 z) :
    D.tail.headD 0=18 ∧ (A.tail.headD 0=17 ∨ A.tail.headD 0=18) ∧
      exitCarry T.tail.reverse 1=1 ∧
      (T.tail.headD 0=11 ∨ T.tail.headD 0=12) := by
  cases F with
  | nil => simp at h14
  | cons f L =>
    have hf : f=14 := by simpa only [List.headD_cons] using h14
    subst f
    cases L with
    | nil => simp at h9
    | cons j H =>
      have hj : j=9 := by simpa only [List.tail_cons,List.headD_cons] using h9
      subst j
      have hHr : exitCarry H.reverse 0=0 := by
        simpa only [List.tail_cons] using hFrr
      obtain ⟨G,D2,hEword,hGr,hDword,hrest⟩ :=
        ThirteenTwelveFourteenLateSecond.fourteen_nine_phase8_two_cells
          H E D hHr hEr hEfull hfull
      have hD2 : bounded D2 := by
        intro x hx
        apply hD x
        rw [hDword]
        exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 18 hx)
      have hAfull2 : A++[z,14]=
          N152CarrySeparation.NeutralRunInverse.aligned (15::18::D2) 1 1 := by
        simpa only [hDword] using hAfull
      have hAshape := ThirteenTwelveFourteenLateSecond.eighteen_aligned_source_second
        D2 A z hD2 hz hAfull2
      have hTcarry := ThirteenTwelveFourteenLateSecond.large_second_residual_carry
        A T z hA hT hz hAshape hTfull
      have hAsecond : A.tail.headD 0=17 ∨ A.tail.headD 0=18 := by
        obtain ⟨a,A2,hAw,ha⟩ := hAshape
        simpa only [hAw,List.tail_cons,List.headD_cons] using ha
      exact ⟨by simp only [hDword,List.tail_cons,List.headD_cons],
        hAsecond,hTcarry.1,hTcarry.2⟩

'''
fixed_start=corr.index('  have hu13 :',corr.index('theorem returning_phase10_twelve_one_late_head_correlations'))
fixed_end=corr.index('  let W :=',fixed_start)
fixed=corr[fixed_start:fixed_end]
body=''' := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨'''+late_fields+'''⟩ :=
    returning_phase10_twelve_one_fourteen_late_reverse
      Q h R z hz hrow10 V B htrace
'''+fixed+'''
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hfull6 : phase8Residual E 0 6=D++[16] := by
    simpa only [hx6,hk0] using hfull
  have hnew : '''+new_cond+''' := by
    intro h14
    have hrow7 : Q 7=8::13::12::F := by
      simpa only [hUword,hu13,hv12] using h7word
    have hnext := same_cap_fourteen_tail_nine
      Q h F hrow7 R z hz hrow10 V B htrace h14
    have hEr0 : exitCarry E.tail.reverse 0=0 := by
      have hh := hlinked
      simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hh
      omega
    have hdata := fourteen_late_second_data
      F E D A T z hD hA hT hz h14 hnext.1 hnext.2 hEr0
      hEfull1 hfull6 hDimage hTi8
    have hold14 := hfourteen h14
    have hlate :
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0=4 ∧
        (Q 13).tail.tail.headD 0=8 ∧ B.tail.headD 0=15 := by
      have hh := hold14.2.2.2.2.2.2
      simp only [ThirteenTwelveFourteenLateReverse.TwoFourteenRows] at hh
      have hr := hdata.2.2.1
      omega
    exact ⟨hdata.1,hdata.2.1,hdata.2.2.1,hdata.2.2.2,
      hlate.1,hlate.2.1,hlate.2.2⟩
  exact ⟨'''+late_fields+''',hnew⟩

#print axioms ThirteenTwelveFourteenLateSecond.fourteen_nine_phase8_two_cells
#print axioms ThirteenTwelveFourteenLateSecond.eighteen_aligned_source_second
#print axioms ThirteenTwelveFourteenLateSecond.large_second_residual_carry
#print axioms returning_phase10_twelve_one_fourteen_late_second
end UniformCapLeftTailDynamics
'''
source=raw+'\n'+helper+header+body
out=here/'RootEightThirteenTwelveFourteenLateSecond.lean'
assert not out.exists()
out.write_text(source)
checks={'schema':'p196-fourteen-late-second-author-source/v1',
 'status':'SOURCE_ONLY_NATIVE_PENDING',
 'source_sha256':hashlib.sha256(source.encode()).hexdigest(),
 'source_utf8_bytes':len(source.encode()),
 'retained_parent_constructor_fields':71,'new_constructor_fields':72,
 'early_projection_fields':158,
 'parent_header_prefix_exact':header.startswith(old_header.replace(old_name,new_name)+' ∧'),
 'endpoint_audits':4,
 'forbidden_tokens_found':bool(re.search(r'\b(?:sorry|admit|axiom)\b',source)),
 'compiler_calls':0,'checker_calls':0,'accepted_replays':0,
 'outside_frozen_completion37':True,'p196_decided':False}
assert checks['parent_header_prefix_exact'] and not checks['forbidden_tokens_found']
(here/'author_validation.json').write_text(json.dumps(checks,indent=2)+'\n')
print(json.dumps(checks))
