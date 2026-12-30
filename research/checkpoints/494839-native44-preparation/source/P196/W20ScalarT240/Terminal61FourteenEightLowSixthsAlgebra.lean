import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61FourteenEightLowSixths
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem low_sixth_ports (r s t u z A B C D : Nat)
    (hA : A≤1) (hB : B≤1) (hC : C≤1) (hD : D≤1)
    (source : r=1 ∨ r=5 ∨ r=6)
    (image62 : s=r%10+(r+A)%10)
    (image63 : t=(s+1)%10+(17+(s+B)/10)%10)
    (cut63 : (t+C)/10=1)
    (image64 : u=(t+1)%10+(t+C)%10)
    (image65 : z=(u+1)%10+4+(u+D)/10)
    (selected65 : z∈[6,7,8]) :
    1≤u ∧ u≤3 ∧ z=u+5 ∧
      (r=5 → A=1) ∧ (r=6 → A=0 ∧ C=0 ∧ u=3) := by
  have bits : ∀ n : Nat, n≤1 → n=0 ∨ n=1 := by
    clear hA hB hC hD source image62 image63 cut63 image64 image65 selected65
    clear r s t u z A B C D
    intro n hn
    omega
  rcases source with rfl | rfl | rfl <;>
    rcases bits A hA with rfl | rfl <;>
    rcases bits B hB with rfl | rfl <;>
    rcases bits C hC with rfl | rfl <;>
    rcases bits D hD with rfl | rfl
  all_goals
    subst s
    subst t
    subst u
    subst z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected65 <;> omega

theorem moving64_sixth_image (u v E : Nat) :
    ((step 64 [15,9,3,14,14,u,v] E).take 6).getD 5 0=
      (v+(u+1)/10)%10+(u+(v+E)/10)%10 := by rfl

theorem moving64_sixth_upper (u v E : Nat)
    (hu : u≤3) (hv : v≤18) (hE : E≤1) :
    (v+(u+1)/10)%10+(u+(v+E)/10)%10≤10+u := by
  have quotient : (v+E)/10≤1 := by omega
  have high : (u+(v+E)/10)%10=u+(v+E)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [high]
  have low := Nat.mod_lt (v+(u+1)/10) (by decide : 0<10)
  omega

#print axioms low_sixth_ports
#print axioms moving64_sixth_image
#print axioms moving64_sixth_upper
end W20ScalarT240.Terminal61FourteenEightLowSixths
