import P196.Boundaries.Scalar240.Suffixes.Penult

namespace W20ScalarT240
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Finite decision of the physically coupled penultimate relation. -/
def penultB (t x y : Nat) : Bool :=
  if t%2=1 then
    decide (¬ ∀ a : Fin 2, ¬ ((x+a.val)/10=scalarCarry t ∧
      y=(x+a.val)%10+(x+scalarCarry t)%10))
  else if t%4=0 then
    decide (¬ ∀ a : Fin 2, ¬ (y=(scalar t+(x+a.val)/10)%10+(x+scalarCarry t)%10))
  else
    decide (¬ ∀ a : Fin 2, ¬ (
      (scalar t+(x+a.val)/10)%10+(x+scalarCarry t)%10=scalar ((t+1)%240) ∧
      ¬ ∀ z : Fin 19, ∀ b : Fin 2, ¬ (
        a.val=(z.val+b.val)/10 ∧ y=(x+a.val)%10+(z.val+(x+scalarCarry t)/10)%10)))

theorem penultB_of_step (t x y : Nat) (h : PenultStep t x y) :
    penultB t x y=true := by
  rcases h with ⟨_,_,a,ha,h⟩
  by_cases ho : t%2=1
  · simp only [penultB,ho,↓reduceIte,decide_eq_true_eq]
    intro hn
    exact hn ⟨a,by omega⟩ (by simpa only [ho,↓reduceIte] using h)
  · by_cases hm : t%4=0
    · simp only [penultB,ho,hm,↓reduceIte,decide_eq_true_eq]
      intro hn
      exact hn ⟨a,by omega⟩ (by simpa only [ho,hm,↓reduceIte] using h)
    · simp only [ho,hm,↓reduceIte] at h
      rcases h with ⟨hs,z,b,hz,hb,he,hy⟩
      simp only [penultB,ho,hm,↓reduceIte,decide_eq_true_eq]
      intro hn
      apply hn ⟨a,by omega⟩
      refine ⟨hs,?_⟩
      intro hzb
      exact hzb ⟨z,by omega⟩ ⟨b,by omega⟩ ⟨he,hy⟩

theorem penultStep_mod12 (t x y : Nat) (h : PenultStep t x y) :
    PenultStep (t%12) x y := by
  have h2 : t%12%2=t%2 := by omega
  have h4 : t%12%4=t%4 := by omega
  have h6 : t%12%6=t%6 := by omega
  have hn : ((t%12+1)%240)%6=((t+1)%240)%6 := by omega
  simpa only [PenultStep,scalarCarry,scalar,h2,h4,h6,hn] using h


#print axioms penultB_of_step
#print axioms penultStep_mod12
end W20ScalarT240
