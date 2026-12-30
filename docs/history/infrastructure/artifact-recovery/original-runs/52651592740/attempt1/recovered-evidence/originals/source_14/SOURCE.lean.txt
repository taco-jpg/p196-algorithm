import P196.W20ScalarT240.Terminal61SixFourFourthAlgebra

namespace W20ScalarT240.Terminal61SixFourSevenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def image65 (w d : Nat) : List Nat :=
  (step 64 [15,9,3,10,w] d).take 4

theorem image65_fourth (w d : Nat) :
    (image65 w d).getD 3 0=
      (w+1)%10+(10+(w+d)/10)%10 := by
  rfl

theorem prefix65 (h : Fin 2) :
    (step 64 [15,9,3,10] h.val).take 3=[5,13,4] := by
  have cases : h.val=0 ∨ h.val=1 := by omega
  rcases cases with hz | ho
  · have he : h=(0 : Fin 2) := Fin.ext hz
    subst h
    rfl
  · have he : h=(1 : Fin 2) := Fin.ext ho
    subst h
    rfl

theorem zero_preimage (w d : Nat) (hw : w≤18) (hd : d≤1)
    (image : (image65 w d).getD 3 0=0) : w=9 ∧ d=0 := by
  rw [image65_fourth] at image
  have q : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  rcases q with q | q
  · have digit : (10+(w+d)/10)%10=0 := by rw [q]
    rw [digit,Nat.add_zero] at image
    omega
  · have digit : (10+(w+d)/10)%10=1 := by rw [q]
    rw [digit] at image
    omega

theorem low_five (l : Nat) (hl : l≤1) :
    (norm [15,9,3,10,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem profile_seven_rows (r a c h : Nat)
    (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile r a c h q62 q63 q64 q65)
    (hr : r=7) : q64=[15,9,3,10] ∧ q65=[5,13,4] := by
  rcases p with p | p | p | p | p | p
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> omega
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> omega
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> omega
  · exact ⟨p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> omega
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> omega

#print axioms image65_fourth
#print axioms prefix65
#print axioms zero_preimage
#print axioms low_five
#print axioms profile_seven_rows
end W20ScalarT240.Terminal61SixFourSevenClosed
