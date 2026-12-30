import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightTenNineClosed
open Terminal65ThirteenEightTenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem row67_nine_fifth (b : Fin 2) :
    (row67 (9 : Fin 19) (0 : Fin 2) b).getD 4 0=9+b.val := by
  have bounded := b.isLt
  have splitB : b.val=0 ∨ b.val=1 := by omega
  rcases splitB with zero | one
  · have eqb : b=(0 : Fin 2) := Fin.ext zero
    simpa only [eqb] using
      (rfl : (row67 (9 : Fin 19) (0 : Fin 2) (0 : Fin 2)).getD 4 0=9+(0 : Fin 2).val)
  · have eqb : b=(1 : Fin 2) := Fin.ext one
    simpa only [eqb] using
      (rfl : (row67 (9 : Fin 19) (0 : Fin 2) (1 : Fin 2)).getD 4 0=9+(1 : Fin 2).val)

theorem nine_ports (a b c : Fin 2)
    (first : (9+a.val)/10=0)
    (third : ((row67 (9 : Fin 19) a b).getD 4 0+c.val)/10=0) :
    a.val=0 ∧ b.val=0 ∧ c.val=0 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have azero : a.val=0 := by omega
  have eqa : a=(0 : Fin 2) := Fin.ext azero
  rw [eqa,row67_nine_fifth] at third
  exact ⟨azero,by omega,by omega⟩

theorem nine_rows :
    row66 (9 : Fin 19) (0 : Fin 2)=[11,6,18,0,9] ∧
    row67 (9 : Fin 19) (0 : Fin 2) (0 : Fin 2)=[11,8,15,9,9] := by
  exact ⟨rfl,rfl⟩

#print axioms row67_nine_fifth
#print axioms nine_ports
#print axioms nine_rows
end W20ScalarT240.Terminal65ThirteenEightTenNineClosed
