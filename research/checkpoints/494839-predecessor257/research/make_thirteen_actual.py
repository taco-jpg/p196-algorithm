from pathlib import Path

root=Path(__file__).resolve().parent
old=(root.parent/'checkpoint256/source/P196/W20ScalarT240/Terminal5ThreeNineSixthActual.lean').read_text()
s=old.replace('import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra\nimport P196.W20ScalarT240.Terminal5ThreeNineFifthActual',
'''import P196.W20ScalarT240.Terminal5ThirteenSmallSixthAlgebra
import P196.W20ScalarT240.Terminal5ThreeNineSixthActual
import P196.W20ScalarT240.Terminal9FourNineSmallActual''')
s=s.replace('namespace W20ScalarT240.Terminal5ThreeNineSixth','namespace W20ScalarT240.Terminal5ThirteenSmallSixth')
s=s.replace('open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization',
            'open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization Terminal5ThreeNineSixth')
s=s.replace('theorem caps_phase5_71039_sixth_profile','theorem caps_phase5_7103913_small_sixth_excluded')
s=s.replace('(n m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,n,m]) :\n    AllowedFifth n ∧ SixthResult n m := by',
'''(m : Nat) (hm : m=2 ∨ m=3 ∨ m=7)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,m]) : False := by''')
a=s.index('  have entry5 :');b=s.index('  obtain ⟨cut5',a);s=s[:a]+s[b:]
a=s.index('  have ports :=');b=s.index('  obtain ⟨a,aa,e5⟩',a)
s=s[:a]+'''  let N : Fin 19 := 13
  let M : Fin 19 := ⟨m,by omega⟩
'''+s[b:]
s=s.replace('getD 4 0=n := by','getD 4 0=13 := by')
a=s.index('  exact ⟨allowed,sixth_certificate');s=s[:a]+'''  have bridge := bridge_certificate M a b c d e hm gate5 gate6 gate7 gate9
  exact Terminal9FourNineSmall.caps_phase9_512149_small_fifth_excluded
    width rows hc base hb hw5 (row9 N M a b c d).getD 4 0
      bridge.2 (q9.trans bridge.1)

theorem caps_phase5_7103913_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,m]) : 9≤m := by
  have old := (Terminal5ThreeNineSixth.caps_phase5_71039_sixth_profile
    width rows hc base hb hw 13 m hentry).2.2.2.2.1 rfl
  rcases old with h | h | h | h
  · exact (caps_phase5_7103913_small_sixth_excluded
      width rows hc base hb hw m (Or.inl h) hentry).elim
  · exact (caps_phase5_7103913_small_sixth_excluded
      width rows hc base hb hw m (Or.inr (Or.inl h)) hentry).elim
  · exact (caps_phase5_7103913_small_sixth_excluded
      width rows hc base hb hw m (Or.inr (Or.inr h)) hentry).elim
  · exact h

#print axioms caps_phase5_7103913_small_sixth_excluded
#print axioms caps_phase5_7103913_sixth_lower
end W20ScalarT240.Terminal5ThirteenSmallSixth
'''
# The result value is one argument; retain explicit parentheses for application parsing.
s=s.replace('hw5 (row9 N M a b c d).getD 4 0','hw5 ((row9 N M a b c d).getD 4 0)')
p=root/'source/P196/W20ScalarT240/Terminal5ThirteenSmallSixthActual.lean'
p.write_text(s)
print(p)
