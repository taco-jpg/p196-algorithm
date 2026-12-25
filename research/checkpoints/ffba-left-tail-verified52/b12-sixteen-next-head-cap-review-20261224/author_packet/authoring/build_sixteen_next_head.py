from pathlib import Path
import hashlib, json, re

R = Path(__file__).resolve().parent
P = Path('/workspace/scratch/ffba608bf883/provenance/completion36_assembly/frozen/source_text/P196/UniformCapLeftTailDynamics')
parent = (R/'RootEightThirteenTwelveLateHeadCorrelations.lean').read_text()
opening = (P/'RootEightPhaseSixThirteenTwelveFourthPullback.lean.txt').read_text()
assert hashlib.sha256(parent.encode()).hexdigest() == 'cc9c6323c0e9a99a22395413f1ec383c043768df944f45152042237569dc8c8c'
assert hashlib.sha256(opening.encode()).hexdigest() == '95fb75845d4a38ca8982bbd9b05ba2d196e2969ae0840c453118ff4db94109d5'
name = 'RootEightThirteenTwelveSixteenNextHead'
dest = R/(name+'.lean')
assert not dest.exists()
pre = parent[parent.index('namespace UniformCapLeftTailDynamics'):parent.index('namespace ThirteenTwelveLateHeadCorrelations')]
constructor = re.search(r'  exact ⟨(hold,h8,h9,.*?)⟩\n\n#print',parent,re.S).group(1)
assert len([x.strip() for x in constructor.replace('\n','').split(',')]) == 70
opening_destructure = re.search(r'  obtain ⟨(oU,oa,oA,.*?)⟩ := hopenCopy',opening,re.S).group(1)
start = parent.index('theorem returning_phase10_twelve_one_late_head_correlations')
end = parent.index(' := by\n',start)
header = parent[start:end].replace('theorem returning_phase10_twelve_one_late_head_correlations',
    'theorem returning_phase10_twelve_one_sixteen_next_head',1)
extra = ''' ∧
          (F.headD 0=16 → F.tail≠[] ∧ D.headD 0=10 ∧ D.tail≠[] ∧
            ThirteenTwelveSixteenNextHead.NextHeadSet (F.tail.headD 0) ∧
            ThirteenTwelveSixteenNextHead.NineNextRows
              (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
              (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) ∧
            (D.tail.headD 0=9 → exitCarry D.tail.tail.reverse 1=1))'''
boundary = '''
private theorem original_sixteen_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F : List Nat)
    (hrow7 : Q 7=8::13::12::F) (h16 : F.headD 0=16) :
    exitCarry F.tail.reverse 0=0 ∧ F.tail≠[] := by
  have hopen := returning_phase0_seven_thirteen_twelve_complete_front Q h F hrow7
  obtain ⟨'''+opening_destructure+'''⟩ := hopen
  have hs := PhaseSixThirteenTwelveFourthPullback.phase6_six_fifteen_sixteen_reverse_zero
    oK F on ohK ohF7 ohn ohnext h16
  obtain ⟨_,L,_,_,_,_,_,hr,hne⟩ := hs
  exact ⟨hr,hne⟩

'''
body = ''' := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨'''+constructor+'''⟩ :=
    returning_phase10_twelve_one_late_head_correlations
      Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hrow7 : Q 7=8::13::12::F := by
    simpa only [hUword,hu13,hv12] using h7word
  have hfixed : x=6 ∧ k=0 := by
    have hrows := hfour
    simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
    omega
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hfull6 : phase8Residual E 0 6=D++[16] := by
    simpa only [hfixed.1,hfixed.2] using hfull
  have hsixteen : F.headD 0=16 → F.tail≠[] ∧ D.headD 0=10 ∧ D.tail≠[] ∧
      ThirteenTwelveSixteenNextHead.NextHeadSet (F.tail.headD 0) ∧
      ThirteenTwelveSixteenNextHead.NineNextRows
        (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
        (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) ∧
      (D.tail.headD 0=9 → exitCarry D.tail.tail.reverse 1=1) := by
    intro hf16
    obtain ⟨hHr,hHne⟩ := original_sixteen_boundary Q h F hrow7 hf16
    have hd10 : D.headD 0=10 := by
      have hrows := hlinked
      simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hrows
      omega
    have hDtr : exitCarry D.tail.reverse 1=1 := by
      have hrows := hlate
      simp only [ThirteenTwelveLateReverseFronts.LateReverseFronts] at hrows
      omega
    have hnew := ThirteenTwelveSixteenNextHead.sixteen_phase8_next_rows
      F E D hF hE hD hf16 hHne hHr hEfull1 hfull6 hDtr
    exact ⟨hHne,hnew⟩
  exact ⟨'''+constructor+''',hsixteen⟩

#print axioms ThirteenTwelveSixteenNextHead.sixteen_phase8_next_rows
#print axioms returning_phase10_twelve_one_sixteen_next_head
end UniformCapLeftTailDynamics
'''
source = '''import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveLateHeadCorrelations
import P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveFourthPullback

/-! The F-head16 arm has nine correlated next-cell states. Complete words,
the original terminal16, and all actual reverse ports remain explicit. -/
'''+pre+(R/'sixteen_next_head_helpers.lean.txt').read_text()+boundary+header+extra+body
dest.write_text(source)
print(json.dumps({'path':str(dest),'bytes':len(source.encode()),'sha256':hashlib.sha256(source.encode()).hexdigest(),
                  'public_endpoints':2,'native_status':'PENDING','selected36':False},indent=2))
