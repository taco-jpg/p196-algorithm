from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent
parent=(R/'RootEightThirteenTwelveLateHeadCorrelations.lean').read_text()
assert hashlib.sha256(parent.encode()).hexdigest()=='cc9c6323c0e9a99a22395413f1ec383c043768df944f45152042237569dc8c8c'
name='RootEightThirteenTwelveFourteenLateReverse'
dest=R/(name+'.lean')
assert not dest.exists()
pre=parent[parent.index('namespace UniformCapLeftTailDynamics'):parent.index('namespace ThirteenTwelveLateHeadCorrelations')]
source='''import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveLateHeadCorrelations
import P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront

/-! The full neutral9 phase8 residual forces the next actual reverse carry
in the F-head14 arm. This removes one late row without excluding F-head14. -/
'''+pre+(R/'fourteen_late_helpers.lean.txt').read_text()+'\n\n'
start=parent.index('theorem returning_phase10_twelve_one_late_head_correlations')
end=parent.index(' := by\n',start)
header=parent[start:end].replace('theorem returning_phase10_twelve_one_late_head_correlations','theorem returning_phase10_twelve_one_fourteen_late_reverse',1)
extra=''' ∧
          (F.headD 0=14 →
            D.headD 0=15 ∧ D.tail≠[] ∧ 10≤D.tail.headD 0 ∧
            exitCarry D.tail.reverse 1=1 ∧ A.headD 0=12 ∧ T.headD 0=11 ∧
            ThirteenTwelveFourteenLateReverse.TwoFourteenRows
              (exitCarry T.tail.reverse 1)
              ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
              ((Q 13).tail.tail.headD 0) (B.tail.headD 0))'''
constructor=re.search(r'  exact ⟨(hold,h8,h9,.*?)⟩\n\n#print',parent,re.S).group(1)
assert len([x.strip() for x in constructor.replace('\n','').split(',')])==70
body=''' := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨'''+constructor+'''⟩ :=
    returning_phase10_twelve_one_late_head_correlations
      Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hfixed : x=6 ∧ k=0 := by
    have hrows := hfour
    simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
    omega
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hfull6 : phase8Residual E 0 6=D++[16] := by
    simpa only [hfixed.1,hfixed.2] using hfull
  have hfourteen : F.headD 0=14 →
      D.headD 0=15 ∧ D.tail≠[] ∧ 10≤D.tail.headD 0 ∧
      exitCarry D.tail.reverse 1=1 ∧ A.headD 0=12 ∧ T.headD 0=11 ∧
      ThirteenTwelveFourteenLateReverse.TwoFourteenRows
        (exitCarry T.tail.reverse 1)
        ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
        ((Q 13).tail.tail.headD 0) (B.tail.headD 0) := by
    intro hf14
    have hboundary : exitCarry F.tail.reverse 0=0 ∧ exitCarry E.tail.reverse 0=0 := by
      have hrows := hlinked
      simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hrows
      omega
    obtain ⟨hd15,hDtail,hDlow,hDr1⟩ :=
      ThirteenTwelveFourteenLateReverse.fourteen_phase8_reverse_carry
        F E D hD hf14 hboundary.1 hboundary.2 hEfull1 hfull6
    have hnewRows := ThirteenTwelveFourteenLateReverse.nine_rows_fourteen_state
      (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
      (T.headD 0) (exitCarry T.tail.reverse 1)
      ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
      ((Q 13).tail.tail.headD 0) (exitCarry (Q 13).tail.tail.tail.reverse 0)
      ((Q 14).tail.tail.headD 0) (exitCarry (Q 14).tail.tail.reverse 0)
      (B.tail.headD 0) hd15 hDr1 hcorrelation hstates
    exact ⟨hd15,hDtail,hDlow,hDr1,hnewRows.1,hnewRows.2.1,hnewRows.2.2⟩
  exact ⟨'''+constructor+''',hfourteen⟩

#print axioms ThirteenTwelveFourteenLateReverse.fourteen_phase8_reverse_carry
#print axioms ThirteenTwelveFourteenLateReverse.nine_rows_fourteen_state
#print axioms returning_phase10_twelve_one_fourteen_late_reverse
end UniformCapLeftTailDynamics
'''
source+='/-- Retain all70 earlier fields and refine the same F-head14 arm. -/\n'+header+extra+body
dest.write_text(source)
print(json.dumps({'path':str(dest),'bytes':len(source.encode()),'sha256':hashlib.sha256(source.encode()).hexdigest(),'endpoints':3,'native_status':'PENDING','selected36':False}))
