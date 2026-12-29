import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightTenEightHigh
open Terminal76Boundary Terminal65ThirteenEightTenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
  have bound := a.isLt
  have casesA : a.val=0 ∨ a.val=1 := by omega
  rcases casesA with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

theorem eight_row67 (a b : Fin 2) :
    row67 (8 : Fin 19) a b=[11,8,15,9,8+a.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> rfl

theorem eight_row68_low (b c : Fin 2) :
    row68 (8 : Fin 19) (0 : Fin 2) b c=[3,18,10,9,17+c.val] := by
  rcases bit_cases c with rfl | rfl <;>
    rw [row68,eight_row67] <;> rfl

theorem eight_row69_low (b c d : Fin 2) :
    row69 (8 : Fin 19) (0 : Fin 2) b c d=[12,10,1,8+c.val] := by
  rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;>
      rw [row69,eight_row68_low] <;> rfl

theorem eight_row68_high (b : Fin 2) :
    row68 (8 : Fin 19) (1 : Fin 2) b (0 : Fin 2)=[3,18,10,9,9] := by
  simpa only [row68,eight_row67] using
    (rfl : (step 67 [11,8,15,9,9] 0).take 5=[3,18,10,9,9])

theorem eight_row69_high (b : Fin 2) :
    row69 (8 : Fin 19) (1 : Fin 2) b (0 : Fin 2) (1 : Fin 2)=[12,10,1,0] := by
  simpa only [row69,eight_row68_high] using
    (rfl : (step 68 [3,18,10,9,9] 1).take 4=[12,10,1,0])

theorem eight_ports (a b c d : Fin 2)
    (third : ((row67 (8 : Fin 19) a b).getD 4 0+c.val)/10=0)
    (fourth : ((row68 (8 : Fin 19) a b c).getD 4 0+d.val)/10=1)
    (future : (row69 (8 : Fin 19) a b c d).getD 3 0≤7) :
    a.val=1 ∧ c.val=0 ∧ d.val=1 ∧
      row69 (8 : Fin 19) a b c d=[12,10,1,0] := by
  have aone : a=(1 : Fin 2) := by
    rcases bit_cases a with zero | one
    · have low : (row69 (8 : Fin 19) (0 : Fin 2) b c d).getD 3 0≤7 := by
        simpa only [zero] using future
      rw [eight_row69_low] at low
      change 8+c.val≤7 at low
      omega
    · exact one
  have source67 := third
  rw [aone,eight_row67] at source67
  change (9+c.val)/10=0 at source67
  have cbound := c.isLt
  have czero : c.val=0 := by omega
  have eqc : c=(0 : Fin 2) := Fin.ext czero
  have source68 := fourth
  rw [aone,eqc,eight_row68_high] at source68
  change (9+d.val)/10=1 at source68
  have dbound := d.isLt
  have done : d.val=1 := by omega
  have eqd : d=(1 : Fin 2) := Fin.ext done
  have final : row69 (8 : Fin 19) a b c d=[12,10,1,0] := by
    simpa only [aone,eqc,eqd] using eight_row69_high b
  exact ⟨congrArg Fin.val aone,czero,done,final⟩

#print axioms eight_row67
#print axioms eight_row68_low
#print axioms eight_row69_low
#print axioms eight_row68_high
#print axioms eight_row69_high
#print axioms eight_ports
end W20ScalarT240.Terminal65ThirteenEightTenEightHigh
