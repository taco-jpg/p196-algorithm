from pathlib import Path
root=Path(__file__).resolve().parent
old=(root/'source/P196/W20ScalarT240/Terminal5ThirteenSmallSixthActual.lean').read_text()
s=old.replace('Terminal5ThirteenSmallSixth','Terminal5ElevenSmallSixth')
s=s.replace('Terminal9FourNineSmallActual','Terminal9FourNineTwelveActual')
s=s.replace('caps_phase5_7103913','caps_phase5_7103911')
s=s.replace('(hm : m=2 ∨ m=3 ∨ m=7)','(hm : m=0 ∨ m=2 ∨ m=5 ∨ m=6)')
s=s.replace('[7,10,3,9,13,m]','[7,10,3,9,11,m]').replace('let N : Fin 19 := 13','let N : Fin 19 := 11')
s=s.replace('getD 4 0=13 := by','getD 4 0=11 := by')
s=s.replace('Terminal9FourNineSmall.caps_phase9_512149_small_fifth_excluded',
            'Terminal9FourNineTwelve.caps_phase9_512149_up_to_twelve_excluded')
a=s.index('theorem caps_phase5_7103911_sixth_lower');s=s[:a]+'''theorem caps_phase5_7103911_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,11,m]) :
    m=3 ∨ m=4 ∨ 7≤m := by
  have ne_one := (Terminal5ThreeNineSixth.caps_phase5_71039_sixth_profile
    width rows hc base hb hw 11 m hentry).2.2.1 rfl
  by_contra h
  have hm : m=0 ∨ m=2 ∨ m=5 ∨ m=6 := by omega
  exact caps_phase5_7103911_small_sixth_excluded width rows hc base hb hw m hm hentry

#print axioms caps_phase5_7103911_small_sixth_excluded
#print axioms caps_phase5_7103911_sixth_profile
end W20ScalarT240.Terminal5ElevenSmallSixth
'''
p=root/'source/P196/W20ScalarT240/Terminal5ElevenSmallSixthActual.lean'
p.write_text(s)
print(p)
