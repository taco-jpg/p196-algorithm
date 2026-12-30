import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightFutureAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenThreeFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source_three (p c s d k : Nat) (hc : c≤1) (hd : d≤1)
    (hp : p=3) (image55 : s=2*p+c)
    (image56 : k=(s+1)%10+(16+(s+d)/10)%10) :
    s=6+c ∧ k=13+c := by
  have hs : s=6+c := by omega
  have hmod : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
  have hdiv : (s+d)/10=0 := Nat.div_eq_of_lt (by omega)
  rw [hmod,hdiv] at image56
  change k=s+1+6 at image56
  exact ⟨hs,by omega⟩

def low58 (e : Fin 2) : List Nat :=
  (step 57 [8,9,7,8,14,13] e.val).take 6
def low59 (e f : Fin 2) : List Nat :=
  (step 58 (low58 e) f.val).take 6
def low60 (e f g : Fin 2) : List Nat :=
  (step 59 (low59 e f) g.val).take 6
def low61 (e f g h : Fin 2) : List Nat :=
  (step 60 (low60 e f g) h.val).take 5

theorem low_row61 : ∀ e f g h : Fin 2,
    low61 e f g h=[7,6,8,14,12+2*e.val+g.val] := by
  decide +kernel

theorem low_cut_impossible (e f g h k : Fin 2)
    (gate : ((low61 e f g h).getD 4 0+k.val)/10=0) : False := by
  rw [low_row61 e f g h] at gate
  change (12+2*e.val+g.val+k.val)/10=0 at gate
  omega

def SourcePort (j x y A b t : Nat) : Prop :=
  ((j=0 ∨ j=2) ∧ x=11 ∧ y=9 ∧ A=1 ∧ b=0 ∧ t=0) ∨
  ((j=0 ∨ j=2) ∧ x=16 ∧ y=9 ∧ A=0 ∧ b=1 ∧ t=9) ∨
  (j=1 ∧ x=6 ∧ y=4 ∧ A=1 ∧ b=1 ∧ t=9)

theorem selected_three (j x y A b t p c : Nat) (hp : p=3)
    (selected :
      ((j=0 ∨ j=2) ∧
        ((x=11 ∧ Terminal56SixSixteenSixteenSeventh.OuterEleven y A b t p c) ∨
         (x=16 ∧ Terminal56SixSixteenSixteenSeventh.OuterSixteen y A b t p c))) ∨
      (j=1 ∧ x=6 ∧ Terminal56SixSixteenSixteenSeventh.Middle y A b t p c)) :
    SourcePort j x y A b t := by
  simp only [Terminal56SixSixteenSixteenSeventh.OuterEleven,
    Terminal56SixSixteenSixteenSeventh.OuterSixteen,
    Terminal56SixSixteenSixteenSeventh.Middle,SourcePort] at *
  omega

#print axioms source_three
#print axioms low_row61
#print axioms low_cut_impossible
#print axioms selected_three
end W20ScalarT240.Terminal56SixSixteenSixteenThreeFuture
