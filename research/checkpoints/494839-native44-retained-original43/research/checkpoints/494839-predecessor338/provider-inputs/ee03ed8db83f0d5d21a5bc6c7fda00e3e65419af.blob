import P196.W20ScalarT240.Terminal17ElevenLowInlet
import P196.W20ScalarT240.Terminal21ThirteenLowFourthAlgebra
import P196.W20ScalarT240.Terminal13TwelveConditionalInverse

namespace W20ScalarT240.Terminal17ElevenHighFifth
open Terminal17ElevenLowInlet Terminal13TwelveConditional
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Profile (v a b c d e : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  b≤1 ∧ d≤1 ∧ e≤1 ∧
  ((((v=10 ∧ a=0 ∧ q18=[1,15,17,3,1]) ∨
     (v=14 ∧ a=1 ∧ q18=[1,15,17,3,10])) ∧ c=1 ∧ e=0 ∧
      q19=[6,7,14,11,4] ∧ q20=[12,15,9,3,10] ∧ q21=[9,5,13,4]) ∨
   (((v=10 ∧ a=1 ∧ q18=[1,15,17,3,2]) ∨
     (v=15 ∧ a=0 ∧ q18=[1,15,17,3,11])) ∧ c=1 ∧
      q19=[6,7,14,11,5] ∧ q20=[12,15,9,3,12] ∧ q21=[9,5,13,6]) ∨
   (((v=11 ∧ a=0 ∧ q18=[1,15,17,3,3]) ∨
     (v=15 ∧ a=1 ∧ q18=[1,15,17,3,12])) ∧ c=0 ∧
      q19=[6,7,14,11,6] ∧ q20=[12,15,9,3,13] ∧ q21=[9,5,13,7]) ∨
   (((v=11 ∧ a=0 ∧ q18=[1,15,17,3,3]) ∨
     (v=15 ∧ a=1 ∧ q18=[1,15,17,3,12])) ∧ c=1 ∧ e=1 ∧
      q19=[6,7,14,11,6] ∧ q20=[12,15,9,3,14] ∧ q21=[9,5,13,8]) ∨
   (((v=11 ∧ a=1 ∧ q18=[1,15,17,3,4]) ∨
     (v=16 ∧ a=0 ∧ q18=[1,15,17,3,13])) ∧ c=0 ∧ e=0 ∧
      q19=[6,7,14,11,7] ∧ q20=[12,15,9,3,15] ∧ q21=[9,5,13,9]))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v a b c d e : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (Profile v a b c d e q18 q19 q20 q21) := by
  unfold Profile
  infer_instance

def Gate (v : Fin 19) (a b c d e : Fin 2) : Prop :=
  (v.val+a.val)/10=1 →
  ((row19 v a b).getD 4 0+c.val)/10=0 →
  Terminal21ThirteenLowFourth.FourthCover ((row21 v a b c d).getD 3 0) e.val →
  Profile v.val a.val b.val c.val d.val e.val
    (row18 v a) (row19 v a b) (row20 v a b c) (row21 v a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate v a b c d e) := by
  unfold Gate Terminal21ThirteenLowFourth.FourthCover
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d e : Fin 2, Gate v a b c d e := by
  decide +kernel

theorem profile_fifth_cover (v a b c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (h : Profile v a b c d e q18 q19 q20 q21) : FiveValues v := by
  unfold FiveValues
  rcases h.2.2.2 with p | p | p | p | p
  all_goals rcases p.1 with s | s <;> omega

#print axioms certificate
#print axioms profile_fifth_cover
end W20ScalarT240.Terminal17ElevenHighFifth
