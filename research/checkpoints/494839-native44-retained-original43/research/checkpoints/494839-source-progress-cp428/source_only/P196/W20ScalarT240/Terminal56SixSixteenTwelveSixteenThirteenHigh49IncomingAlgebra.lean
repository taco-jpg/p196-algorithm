import Lean
import P196.W20ScalarT240.Terminal49HighTenElevenSeventhAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenFourClosedAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenHigh49Incoming
open Terminal56SixSixteenTwelveSixteenFourClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def doubled (lo x h : Nat) : Nat := (x+lo)%10+(x+h)%10
def image51 (m u b : Nat) : Nat :=
  (u+m)%10+(9+9*m+(u+b)/10)%10

theorem seventh_selection (m u b c : Nat)
    (hm : m≤1) (hu : u≤18) (hb : b≤1) (hc : c≤1)
    (gate : (image51 m u b+c)/10=1)
    (image : doubled 0 (image51 m u b) c=5) :
    image51 m u b=12 ∧ c=1 ∧ (u=3 ∨ u=12) := by
  have bound : image51 m u b≤18 := by unfold image51; omega
  have chosen : image51 m u b=12 ∧ c=1 := by
    unfold doubled at image
    omega
  refine ⟨chosen.1,chosen.2,?_⟩
  have cases : m=0 ∨ m=1 := by omega
  have value := chosen.1
  rcases cases with rfl | rfl <;> unfold image51 at value <;> omega

theorem eighth_selection (u x b c : Nat)
    (hu : u=3 ∨ u=12) (hx : x≤18) (hb : b≤1) (hc : c≤1)
    (gate : (reflected u x (u/10) b+c)/10=1)
    (image : doubled 1 (reflected u x (u/10) b) c=2 ∨
      doubled 1 (reflected u x (u/10) b) c=11) :
    reflected u x (u/10) b=10 ∧ c=1 ∧
      (x=7 ∨ x=16) ∧ doubled 1 (reflected u x (u/10) b) c=2 := by
  rcases hu with rfl | rfl <;> unfold reflected doubled at * <;> omega

theorem ninth_selection (x z b c : Nat)
    (hx : x=7 ∨ x=16) (hz : z≤18) (hb : b≤1) (hc : c≤1)
    (gate : (reflected x z (x/10) b+c)/10=1)
    (image : doubled 1 (reflected x z (x/10) b) c=7 ∨
      doubled 1 (reflected x z (x/10) b) c=16) :
    (doubled 1 (reflected x z (x/10) b) c=7 ∧
      reflected x z (x/10) b=13 ∧ c=0 ∧ (z=6 ∨ z=15)) ∨
    (doubled 1 (reflected x z (x/10) b) c=16 ∧
      reflected x z (x/10) b=17 ∧ c=1 ∧ x=7 ∧ z=9 ∧ b=1) := by
  rcases hx with rfl | rfl <;> unfold reflected doubled at * <;> omega

theorem shifted_tenth_lower (z x lo b : Nat)
    (hz : z=6 ∨ z=15) (hx : x≤18) (hb : b≤1) :
    5≤reflected z x lo b := by
  rcases hz with rfl | rfl <;> unfold reflected <;> omega

theorem tenth_selection (y c t e : Nat)
    (hy : y≤18) (hc : c≤1) (ht : t≤18) (he : e≤1)
    (lower : 5≤y) (gate : (y+c)/10=0)
    (image : t=doubled 1 y c)
    (target : reflected 7 t 0 e=10 ∨ reflected 7 t 0 e=13) :
    (t=12 ∧ y=5 ∧ c=1 ∧ reflected 7 t 0 e=10) ∨
    (t=15 ∧ y=7 ∧ c=0 ∧ reflected 7 t 0 e=13) := by
  unfold doubled reflected at *
  omega

#print axioms seventh_selection
#print axioms eighth_selection
#print axioms ninth_selection
#print axioms shifted_tenth_lower
#print axioms tenth_selection
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenHigh49Incoming
