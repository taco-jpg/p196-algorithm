import P196.W20ScalarT240.Terminal57EightFifthAlgebra

namespace W20ScalarT240.Terminal57EightHighCarryProjection
open Terminal57EightFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem nine : ∀ b c d : Fin 2,
    (row61 9 1 b c d).getD 3 0∈[13,14,16] →
    (b.val=1 ∨ c.val=1) → c.val=1 := by
  decide +kernel

private theorem fourteen : ∀ b c d : Fin 2,
    (row61 14 1 b c d).getD 3 0∈[13,14,16] →
    (b.val=1 ∨ c.val=1) → c.val=1 := by
  decide +kernel

private theorem ten : ∀ a b c d : Fin 2,
    (row61 10 a b c d).getD 2 0=8 →
    (row61 10 a b c d).getD 3 0∈[13,14,16] →
    a.val+c.val=1 ∧ (row61 10 a b c d).getD 3 0=16 ∧
      (a.val=0 ∨ d.val=0) := by
  decide +kernel

private theorem fifteen : ∀ a b c d : Fin 2,
    (row61 15 a b c d).getD 2 0=8 →
    (row61 15 a b c d).getD 3 0∈[13,14,16] →
    a.val=0 ∧ c.val=0 ∧ d.val=0 ∧ (row61 15 a b c d).getD 3 0=16 := by
  decide +kernel

theorem high_nine_fourteen (y : Fin 19) (a b c d : Fin 2)
    (hy : y.val=9 ∨ y.val=14) (ha : a.val=1)
    (hw : (row61 y a b c d).getD 3 0∈[13,14,16])
    (hcuts : b.val=1 ∨ c.val=1) : c.val=1 := by
  have ea : a=(1 : Fin 2) := Fin.ext ha
  subst a
  rcases hy with hy | hy
  · have ey : y=(9 : Fin 19) := Fin.ext hy
    subst y
    exact nine b c d hw hcuts
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    subst y
    exact fourteen b c d hw hcuts

theorem high_ten (y : Fin 19) (a b c d : Fin 2)
    (hy : y.val=10)
    (hz : (row61 y a b c d).getD 2 0=8)
    (hw : (row61 y a b c d).getD 3 0∈[13,14,16]) :
    a.val+c.val=1 ∧ (row61 y a b c d).getD 3 0=16 ∧
      (a.val=0 ∨ d.val=0) := by
  have ey : y=(10 : Fin 19) := Fin.ext hy
  subst y
  exact ten a b c d hz hw

theorem high_fifteen (y : Fin 19) (a b c d : Fin 2)
    (hy : y.val=15)
    (hz : (row61 y a b c d).getD 2 0=8)
    (hw : (row61 y a b c d).getD 3 0∈[13,14,16]) :
    a.val=0 ∧ c.val=0 ∧ d.val=0 ∧ (row61 y a b c d).getD 3 0=16 := by
  have ey : y=(15 : Fin 19) := Fin.ext hy
  subst y
  exact fifteen a b c d hz hw

theorem source_twelve (u D y a : Nat)
    (p : SixthPort u D y a) (hu : u=12) : y=10 := by
  simp only [SixthPort,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals omega

theorem source_seventeen (u D y a : Nat)
    (p : SixthPort u D y a) (hu : u=17) : y=15 := by
  simp only [SixthPort,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals omega

#print axioms high_nine_fourteen
#print axioms high_ten
#print axioms high_fifteen
#print axioms source_twelve
#print axioms source_seventeen
end W20ScalarT240.Terminal57EightHighCarryProjection
