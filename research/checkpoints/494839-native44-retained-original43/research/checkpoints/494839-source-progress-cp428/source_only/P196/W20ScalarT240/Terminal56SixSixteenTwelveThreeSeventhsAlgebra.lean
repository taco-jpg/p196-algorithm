import P196.W20ScalarT240.Terminal56SixSixteenTwelveSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveThreeSevenths
open Terminal56SixSixteenTwelveSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def MiddleImage (y a t z b : Nat) : Prop :=
  (y,a,t,z,b)∈[(1,0,2,3,0),(3,0,6,7,0),(3,1,7,8,0),
    (5,1,11,3,1),(7,1,15,7,1),(8,0,16,8,1)]

def OuterImage (y a t z b : Nat) : Prop :=
  (y,a,t,z,b)∈[(5,0,11,3,1),(7,0,15,7,1),(7,1,16,8,1)]

theorem middle_refined : ∀ (y : Fin 10) (a c : Fin 2),
    (y.val+a.val)/10=0 → tail55 0 y a c∈[3,7,8] →
    MiddleImage y.val a.val (tail54 0 y a) (tail55 0 y a c)
      ((tail54 0 y a+c.val)/10) := by
  unfold MiddleImage tail55 tail54
  decide +kernel

theorem outer_refined : ∀ (y : Fin 10) (a c : Fin 2),
    5≤y.val → (y.val+a.val)/10=0 → tail55 1 y a c∈[3,7,8] →
    OuterImage y.val a.val (tail54 1 y a) (tail55 1 y a c)
      ((tail54 1 y a+c.val)/10) := by
  unfold OuterImage tail55 tail54
  decide +kernel

theorem outer_preimage (r d y : Nat) (hr : r≤18) (hd : d≤1)
    (values : y∈[5,7])
    (image : y=r%10+(5+(r+d)/10)%10) :
    (y=5 ∧ r=0) ∨ (y=7 ∧ (r=2 ∨ r=11)) := by
  have hq : (r+d)/10≤1 := by omega
  have small : (5+(r+d)/10)%10=5+(r+d)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [small] at image
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  by_cases low : r<10
  · have remainder : r%10=r := Nat.mod_eq_of_lt low
    rw [remainder] at image
    rcases values with five | seven
    · left
      omega
    · right
      refine ⟨seven,Or.inl ?_⟩
      omega
  · have quotient : (r+d)/10=1 := by omega
    have remainder : r%10=r-10 := by omega
    rw [remainder,quotient] at image
    right
    refine ⟨?_,Or.inr ?_⟩ <;> omega

#print axioms middle_refined
#print axioms outer_refined
#print axioms outer_preimage
end W20ScalarT240.Terminal56SixSixteenTwelveThreeSevenths
