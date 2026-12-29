import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthAlgebra

namespace W20ScalarT240.Terminal61FourteenEightFourClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- A new fixed fifth65=4/high-cut image, with independent later inlets. -/
theorem ten_four_high_image : ∀ b c : Fin 2,
    Terminal65ThirteenEightTenFifth.row68 4 1 b c=[3,18,10,9,3+c.val] := by
  decide +kernel

theorem ten_four_cut_zero (a b c d : Fin 2)
    (last : ((Terminal65ThirteenEightTenFifth.row68 4 a b c).getD 4 0+d.val)/10=1) :
    a.val=0 := by
  have choices : a.val=0 ∨ a.val=1 := by omega
  rcases choices with zero | one
  · exact zero
  · have ea : a=(1 : Fin 2) := Fin.ext one
    rw [ea,ten_four_high_image b c] at last
    change (3+c.val+d.val)/10=1 at last
    have hc : c.val≤1 := Nat.le_of_lt_succ c.isLt
    have hd : d.val≤1 := Nat.le_of_lt_succ d.isLt
    omega

theorem source_nine (u d : Nat) (hu : u≤18) (hd : d≤1)
    (image : (u+1)%10+4+(u+d)/10=4) : u=9 ∧ d=0 := by
  have zero : (u+d)/10=0 := by omega
  have bound : u≤9 := by omega
  have notSmall : ¬u≤8 := by
    intro small
    have digit : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    rw [digit,zero] at image
    omega
  have unine : u=9 := by omega
  have dzero : d=0 := by rw [unine] at zero; omega
  exact ⟨unine,dzero⟩

#print axioms ten_four_high_image
#print axioms ten_four_cut_zero
#print axioms source_nine
end W20ScalarT240.Terminal61FourteenEightFourClosed
