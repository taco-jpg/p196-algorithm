import P196.NeutralNineCap.EightBulkSixteenTwelveOpening
import P196.NeutralNineCap.EightBulkSeventeenTwelveOpening
import P196.NeutralNineCap.EightBulkEighteenTwelveOpening

/-! Assemble the three original third12 branch restrictions into one
necessary six-pair domain. This reuses those branch results; it does not
assert a returning cap for any listed pair. -/
namespace NeutralNineCap.EightBulkTwelveOneFifthDomain
open NeutralNineCap.EightBulkRotation
set_option Elab.async false

def FifthDomain (s x : Nat) : Prop :=
  (x=16 ∧ (s=1 ∨ s=2)) ∨
  (x=17 ∧ s=10) ∨
  (x=18 ∧ (s=1 ∨ s=2 ∨ s=5))

theorem returning_full_twelve_one_fifth_domain
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s x : Nat)
    (hroot : word 0++R 0=P++[s,x,12,1,4]) : FifthDomain s x := by
  have hshort : word 0++R 0=(P++[s])++[x,12,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hx := EightBulkTwelveOneOpening.returning_full_twelve_one_fourth_options
    k R hk h (P++[s]) x hshort
  unfold FifthDomain
  rcases hx with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,
      EightBulkSixteenTwelveOpening.returning_full_sixteen_twelve_predecessor_one_or_two
        k R hk h P s hroot⟩
  · exact Or.inr (Or.inl ⟨rfl,
      (EightBulkSeventeenTwelveOpening.returning_full_seventeen_twelve_predecessor_ten
        k R hk h P s hroot).1⟩)
  · exact Or.inr (Or.inr ⟨rfl,
      EightBulkEighteenTwelveOpening.returning_full_eighteen_twelve_predecessor_one_two_or_five
        k R hk h P s hroot⟩)

theorem returning_cap_twelve_one_fifth_domain
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s x : Nat) (hroot : R 0=P++[s,x,12,1,4]) :
    FifthDomain s x := by
  apply returning_full_twelve_one_fifth_domain k R hk h (word 0++P) s x
  simp only [hroot,List.append_assoc]

#print axioms returning_full_twelve_one_fifth_domain
#print axioms returning_cap_twelve_one_fifth_domain
end NeutralNineCap.EightBulkTwelveOneFifthDomain
