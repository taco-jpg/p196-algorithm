import P196.W20ScalarT240.Terminal13LowOneExcluded
import P196.W20ScalarT240.Terminal13LowFifthEight

/-! Width-free composition of the accepted low11 width bound and the
new fifth-one exclusion. Every coefficient and carry belongs to the same row. -/
namespace W20ScalarT240.Terminal13LowFifthSeven
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def LowCover (v a : Nat) : Prop :=
  (v=2 ∧ a=0) ∨ (v=3 ∧ a=0) ∨ (v=4 ∧ a=0) ∨
  (v=6 ∧ a=1) ∨ (v=7 ∧ a=1) ∨ (v=8 ∧ a=1)

def SevenCover (k v a : Nat) : Prop :=
  (k=0 ∧ LowCover v a) ∨ (k=1 ∧ v=12 ∧ a=1)

theorem caps_low11_phase13_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hone : (rows.getD (base+13) []).getD 4 0=1) : False := by
  exact Terminal13LowOne.caps_phase13_low_one_excluded width rows hc base hb
    (Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry)
    k11 hentry hone

theorem caps_low11_phase13_seven_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val]) :
    SevenCover
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
      ((rows.getD (base+13) []).getD 4 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5) := by
  have cover := Terminal13LowFifthEight.caps_low11_phase13_eight_cover
    width rows hc base hb k11 hentry
  rcases cover with ⟨hk,low⟩ | high
  · rcases low with p1 | p2 | p3 | p4 | p6 | p7 | p8
    · exact False.elim (caps_low11_phase13_one_excluded width rows hc base hb k11 hentry p1.1)
    · exact Or.inl ⟨hk,Or.inl p2⟩
    · exact Or.inl ⟨hk,Or.inr (Or.inl p3)⟩
    · exact Or.inl ⟨hk,Or.inr (Or.inr (Or.inl p4))⟩
    · exact Or.inl ⟨hk,Or.inr (Or.inr (Or.inr (Or.inl p6)))⟩
    · exact Or.inl ⟨hk,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p7))))⟩
    · exact Or.inl ⟨hk,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p8))))⟩
  · exact Or.inr high

theorem caps_low11_zero13_six_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hzero : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=0) :
    LowCover ((rows.getD (base+13) []).getD 4 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5) := by
  have cover := caps_low11_phase13_seven_cover width rows hc base hb k11 hentry
  rcases cover with low | high
  · exact low.2
  · omega

#print axioms caps_low11_phase13_one_excluded
#print axioms caps_low11_phase13_seven_cover
#print axioms caps_low11_zero13_six_cover
end W20ScalarT240.Terminal13LowFifthSeven
