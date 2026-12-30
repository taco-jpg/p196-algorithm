import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61FourteenEightHighSixths
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seven_eight_ports
    (r s t u v A B C D : Nat)
    (ha : A≤1) (hb : B≤1) (hc : C≤1) (hd : D≤1)
    (source : r=7 ∨ r=8)
    (cut61 : (r+A)/10=0)
    (next62 : s=r%10+(r+A)%10)
    (next63 : t=(s+1)%10+(17+(s+B)/10)%10)
    (cut63 : (t+C)/10=1)
    (next64 : u=(t+1)%10+(t+C)%10)
    (future65 : v=(u+1)%10+4+(u+D)/10)
    (selected65 : v∈[6,7,8]) :
    (r=7 ∧ A=1 ∧ C=1 ∧ u=10 ∧ v=6) ∨
    (r=8 ∧ A=0 ∧ u=11+C ∧ v=7+C) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected65
  have choicesA : A=0 ∨ A=1 := by omega
  have choicesB : B=0 ∨ B=1 := by omega
  have choicesC : C=0 ∨ C=1 := by omega
  have choicesD : D=0 ∨ D=1 := by omega
  rcases source with source | source <;>
    rcases choicesA with choicesA | choicesA <;>
    rcases choicesB with choicesB | choicesB <;>
    rcases choicesC with choicesC | choicesC <;>
    rcases choicesD with choicesD | choicesD <;> omega

theorem moving64_sixth_image (u v e : Nat) :
    (step 64 [15,9,3,14,14,u,v] e).getD 5 0 =
      (v+(u+1)/10)%10+(u+(v+e)/10)%10 := by
  rfl

theorem moving64_sixth_upper (u v e : Nat)
    (hu0 : 10≤u) (hu1 : u≤12) (hv : v≤18) (he : e≤1) :
    (v+(u+1)/10)%10+(u+(v+e)/10)%10≤u := by
  omega

#print axioms seven_eight_ports
#print axioms moving64_sixth_image
#print axioms moving64_sixth_upper
end W20ScalarT240.Terminal61FourteenEightHighSixths
