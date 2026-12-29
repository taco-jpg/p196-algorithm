import P196.W20ScalarT240.Terminal29ThirteenSixteenFifthAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenNineHighSixth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def image25 (w d : Nat) : List Nat :=
  (step 24 [14,3,18,5,8,1,w] d).take 6

def ImageGate (w : Fin 19) (d : Fin 2) : Prop :=
  (image25 w.val d.val).getD 5 0=w.val%10+1+(w.val+d.val)/10 ∧
  (image25 w.val d.val).getD 5 0≤11 ∧
  ((image25 w.val d.val).getD 5 0=11 → w.val=9 ∧ d.val=1)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w : Fin 19) (d : Fin 2) :
    Decidable (ImageGate w d) := by
  unfold ImageGate
  infer_instance

private theorem image_0 : ∀ d : Fin 2, ImageGate 0 d := by
  decide +kernel

private theorem image_1 : ∀ d : Fin 2, ImageGate 1 d := by
  decide +kernel

private theorem image_2 : ∀ d : Fin 2, ImageGate 2 d := by
  decide +kernel

private theorem image_3 : ∀ d : Fin 2, ImageGate 3 d := by
  decide +kernel

private theorem image_4 : ∀ d : Fin 2, ImageGate 4 d := by
  decide +kernel

private theorem image_5 : ∀ d : Fin 2, ImageGate 5 d := by
  decide +kernel

private theorem image_6 : ∀ d : Fin 2, ImageGate 6 d := by
  decide +kernel

private theorem image_7 : ∀ d : Fin 2, ImageGate 7 d := by
  decide +kernel

private theorem image_8 : ∀ d : Fin 2, ImageGate 8 d := by
  decide +kernel

private theorem image_9 : ∀ d : Fin 2, ImageGate 9 d := by
  decide +kernel

private theorem image_10 : ∀ d : Fin 2, ImageGate 10 d := by
  decide +kernel

private theorem image_11 : ∀ d : Fin 2, ImageGate 11 d := by
  decide +kernel

private theorem image_12 : ∀ d : Fin 2, ImageGate 12 d := by
  decide +kernel

private theorem image_13 : ∀ d : Fin 2, ImageGate 13 d := by
  decide +kernel

private theorem image_14 : ∀ d : Fin 2, ImageGate 14 d := by
  decide +kernel

private theorem image_15 : ∀ d : Fin 2, ImageGate 15 d := by
  decide +kernel

private theorem image_16 : ∀ d : Fin 2, ImageGate 16 d := by
  decide +kernel

private theorem image_17 : ∀ d : Fin 2, ImageGate 17 d := by
  decide +kernel

private theorem image_18 : ∀ d : Fin 2, ImageGate 18 d := by
  decide +kernel

theorem image_certificate (w : Fin 19) (d : Fin 2) : ImageGate w d := by
  rcases w with ⟨w,hw⟩
  have choices : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact image_0 d
  · exact image_1 d
  · exact image_2 d
  · exact image_3 d
  · exact image_4 d
  · exact image_5 d
  · exact image_6 d
  · exact image_7 d
  · exact image_8 d
  · exact image_9 d
  · exact image_10 d
  · exact image_11 d
  · exact image_12 d
  · exact image_13 d
  · exact image_14 d
  · exact image_15 d
  · exact image_16 d
  · exact image_17 d
  · exact image_18 d

theorem tail_upper_nine (z a c d y : Nat)
    (selected : Terminal29ThirteenSixteenFifth.TailCases z a c d y)
    (upper : z≤10) : z=9 ∧ a=1 ∧ c=0 ∧ y=7 := by
  rcases selected with h | h
  · exact h
  · rcases h.1 with h | h <;> omega

theorem incoming_seven_ports (y a c x : Nat)
    (selected : Terminal29ThirteenSixteenFifth.IncomingCases y a c x)
    (seven : y=7) : a=0 ∧ x=7+c := by
  rcases selected with h | h
  · rcases h.1 with h | h <;> omega
  · rcases h.1 with h0 | h0
    · omega
    · exact ⟨h0.2,h.2⟩

#print axioms image_certificate
#print axioms tail_upper_nine
#print axioms incoming_seven_ports
end W20ScalarT240.Terminal13SevenTenThirteenNineHighSixth
