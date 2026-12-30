import P196.W20ScalarT240.Terminal65SeventeenSevenEdgeFifthAlgebra
import P196.W20ScalarT240.Terminal65SeventeenTwoThreeFutureAlgebra

namespace W20ScalarT240.Terminal65SeventeenThreeClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem first_rows : ∀ b : Fin 2,
    Terminal65SeventeenFourth.row66 17 (3 : Fin 19) (0 : Fin 2)=[11,15,15,7] ∧
    Terminal65SeventeenFourth.row67 17 (3 : Fin 19) (0 : Fin 2) b=[11,8,12,13] := by
  decide +kernel

theorem fourth69_image (w d : Nat) :
    (step 68 [3,18,5,8,w] d).getD 3 0=
      w%10+(8+(w+d)/10)%10 := by
  rfl

theorem fourth69_eight_inverse (w d : Nat) (hw : w≤18) (hd : d≤1)
    (image : w%10+(8+(w+d)/10)%10=8) : w=0 := by
  have cases : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  rcases cases with zero | one
  · rw [zero] at image
    change w%10+8=8 at image
    omega
  · rw [one] at image
    change w%10+9=8 at image
    omega

theorem fifth68_image (v g : Nat) :
    (step 67 [11,8,12,13,v] g).getD 4 0=
      (v+1)%10+(v+g)%10 := by
  rfl

theorem fifth68_zero_inverse (v g : Nat) (hv : v≤18) (hg : g≤1)
    (image : (v+1)%10+(v+g)%10=0) : v=9 ∧ g=1 := by
  have cases : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
  rcases cases with zero | one <;> omega

theorem fifth67_image (u f : Nat) :
    (step 66 [11,15,15,7,u] f).getD 4 0=
      u%10+(7+(u+f)/10)%10 := by
  rfl

theorem fifth67_nine_inverse (u f : Nat) (hu : u≤18) (hf : f≤1)
    (image : u%10+(7+(u+f)/10)%10=9) : u=2 ∨ u=11 := by
  have cases : (u+f)/10=0 ∨ (u+f)/10=1 := by omega
  rcases cases with zero | one
  · rw [zero] at image
    change u%10+7=9 at image
    omega
  · rw [one] at image
    change u%10+8=9 at image
    omega

theorem sixth67_two_image (u f : Nat) :
    (step 66 [11,15,15,7,2,u] f).getD 5 0=
      u%10+(2+(u+f)/10)%10 := by
  rfl

theorem sixth67_eleven_image (u f : Nat) :
    (step 66 [11,15,15,7,11,u] f).getD 5 0=
      (u+1)%10+(11+(u+f)/10)%10 := by
  rfl

#print axioms first_rows
#print axioms fourth69_image
#print axioms fourth69_eight_inverse
#print axioms fifth68_image
#print axioms fifth68_zero_inverse
#print axioms fifth67_image
#print axioms fifth67_nine_inverse
#print axioms sixth67_two_image
#print axioms sixth67_eleven_image
end W20ScalarT240.Terminal65SeventeenThreeClosed
