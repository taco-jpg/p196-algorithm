import P196.W20ScalarT240.Terminal56SixFifthThreeAlgebra
import P196.W20ScalarT240.Terminal56SixSixthAlgebra

namespace W20ScalarT240.Terminal55ThreeFiveSeven
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- One further actual shifted54 column; low54cut3 and high54cut5
remain separate inlets. The accepted fourth54 cover is a premise. -/
theorem seven_reflection (v u l h : Nat)
    (hv : v=3 ∨ v=12) (hu : u≤18) (hl : l≤1) (hh : h≤1)
    (image : (u+(v+l)/10)%10+(v+(u+h)/10)%10=7) :
    (u=4 ∨ u=13) ∧ (u+h)%10≤5 := by
  have quotient : (u+h)/10≤1 := by omega
  have quotientCases : (u+h)/10=0 ∨ (u+h)/10=1 := by omega
  rcases hv with rfl | rfl
  · have low : (3+l)/10=0 := by omega
    rw [low,Nat.add_zero] at image
    rcases quotientCases with qzero | qone
    · rw [qzero] at image
      change u%10+3=7 at image
      omega
    · rw [qone] at image
      change u%10+4=7 at image
      omega
  · have low : (12+l)/10=1 := by omega
    rw [low] at image
    rcases quotientCases with qzero | qone
    · rw [qzero] at image
      change (u+1)%10+2=7 at image
      omega
    · rw [qone] at image
      change (u+1)%10+3=7 at image
      omega

theorem fifth_fifteen : ∀ u : Fin 19, ∀ c : Fin 2,
    (u.val+c.val)/10=0 →
    ((step 55 [7,6,3,5,u.val] c.val).take 5).getD 4 0=15 →
    u.val=7 ∧ c.val=1 := by
  decide +kernel

theorem next_bound : ∀ v : Fin 19, ∀ f : Fin 2,
    (v.val+f.val)/10=1 → v.val≤14 →
    ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0≤9 := by
  decide +kernel

theorem restricted_triples (y h a : Nat) (q57 : List Nat)
    (p : Terminal56SixSixth.Profile y h a q57) (hy : y≤9) :
    (y,h,a)∈[(3,0,1),(4,0,0),(8,0,1)] := by
  rcases p with p | p | p
  all_goals
    have ha := p.2.1
    rcases p.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp_all

theorem restricted_values (y h a : Nat)
    (p : (y,h,a)∈[(3,0,1),(4,0,0),(8,0,1)]) :
    y∈[3,4,8] ∧ h=0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p ⊢
  omega

#print axioms seven_reflection
#print axioms fifth_fifteen
#print axioms next_bound
#print axioms restricted_triples
#print axioms restricted_values
end W20ScalarT240.Terminal55ThreeFiveSeven
