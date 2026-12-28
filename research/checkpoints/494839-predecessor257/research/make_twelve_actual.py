from pathlib import Path
root=Path(__file__).resolve().parent
old=(root/'source/P196/W20ScalarT240/Terminal9FourNineSmallActual.lean').read_text()
s=old.replace('import P196.W20ScalarT240.Terminal9FourNineSmallAlgebra',
'''import P196.W20ScalarT240.Terminal9FourNineTwelveAlgebra
import P196.W20ScalarT240.Terminal9FourNineSmallActual''')
s=s.replace('namespace W20ScalarT240.Terminal9FourNineSmall','namespace W20ScalarT240.Terminal9FourNineTwelve')
s=s.replace('open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization',
            'open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization Terminal9FourNineSmall')
s=s.replace('caps_phase9_512149_small_fifth_excluded','caps_phase9_512149_fifth_twelve_excluded')
s=s.replace('(hp : p=9 ∨ p=10 ∨ p=11)','(hp : p=12)')
s=s.replace('  exact small_certificate P a b c d e f g hp gate9 gate11 gate13 gate15',
'''  have p12 : P=(12 : Fin 19) := Fin.ext hp
  have cert : SmallGate P a b c d e f g := by
    simpa only [p12] using twelve_certificate a b c d e f g
  exact cert gate9 gate11 gate13 gate15''')
a=s.index('#print axioms');s=s[:a]+'''theorem caps_phase9_512149_up_to_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=9 ∨ p=10 ∨ p=11 ∨ p=12)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,9,p]) : False := by
  rcases hp with h | h | h | h
  · exact caps_phase9_512149_small_fifth_excluded
      width rows hc base hb hw p (Or.inl h) hentry
  · exact caps_phase9_512149_small_fifth_excluded
      width rows hc base hb hw p (Or.inr (Or.inl h)) hentry
  · exact caps_phase9_512149_small_fifth_excluded
      width rows hc base hb hw p (Or.inr (Or.inr h)) hentry
  · exact caps_phase9_512149_fifth_twelve_excluded width rows hc base hb hw p h hentry

#print axioms caps_phase9_512149_fifth_twelve_excluded
#print axioms caps_phase9_512149_up_to_twelve_excluded
end W20ScalarT240.Terminal9FourNineTwelve
'''
p=root/'source/P196/W20ScalarT240/Terminal9FourNineTwelveActual.lean'
p.write_text(s)
print(p)
