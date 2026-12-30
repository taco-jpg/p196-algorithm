from pathlib import Path
root=Path(__file__).resolve().parent
old=(root.parent/'checkpoint257/source/P196/W20ScalarT240/Terminal5ThirteenSmallSixthActual.lean').read_text()
s=old.replace('Terminal5ThirteenSmallSixth','Terminal5TwelveTwoSix')
s=s.replace('import P196.W20ScalarT240.Terminal9FourNineSmallActual','import P196.W20ScalarT240.Terminal9FourFourteenSmallActual\nimport P196.W20ScalarT240.Terminal9FourThirteenActual')
s=s.replace('caps_phase5_7103913_small_sixth_excluded','caps_phase5_7103912_two_six_excluded_of_selection')
s=s.replace('(hm : m=2 ∨ m=3 ∨ m=7)','(hm : m=2 ∨ m=6)').replace('[7,10,3,9,13,m]','[7,10,3,9,12,m]')
s=s.replace('(hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,12,m]) : False := by', '''(hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,12,m])
    (h17 : Terminal9FourFourteenSmall.Selection ((rows.getD (base+17) []).getD 1 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 2)) : False := by''')
s=s.replace('let N : Fin 19 := 13','let N : Fin 19 := 12').replace('getD 4 0=13 := by','getD 4 0=12 := by')
a=s.index('  have bridge :=');s=s[:a]+'''  have image := image_certificate M a b c d e hm gate5 gate6 gate7 gate9
  rcases image with h13 | h14
  · have q94 : (rows.getD (base+9) []).take 4=[5,12,14,13] := by
      have hq := congrArg (fun q : List Nat => q.take 4) q9
      simpa only [List.take_take] using hq.trans h13
    exact Terminal9FourThirteen.caps_phase9_5121413_excluded width rows hc base hb hw4 q94
  · exact Terminal9FourFourteenSmall.caps_phase9_5121414_small_excluded_of_selection
      width rows hc base hb hw5 ((row9 N M a b c d).getD 4 0) h14.2 (q9.trans h14.1) h17

#print axioms caps_phase5_7103912_two_six_excluded_of_selection
end W20ScalarT240.Terminal5TwelveTwoSix
'''
p=root/'source/P196/W20ScalarT240/Terminal5TwelveTwoSixActual.lean'
p.write_text(s);print(p)
