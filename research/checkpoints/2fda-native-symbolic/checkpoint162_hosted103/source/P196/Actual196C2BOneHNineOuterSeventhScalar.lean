import Std

/-!
A pure arithmetic consequence of the retained H9 outer maps.
Every reverse carry remains a separate argument.
No actual-orbit or standalone prefix exclusion is asserted here.
-/
namespace Actual196C2BOneHNineOuterSeventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def HNineOuterSeventhCases
    (c d a b g e z v w : Nat) : Prop :=
  (c=0 ∧ a=1 ∧ e=b ∧
    ((b=0 ∧ g=0 ∧ z=0 ∧ v=7 ∧ w=18) ∨
     (b=0 ∧ g=1 ∧ z=1 ∧ v=8 ∧ w=9) ∨
     (b=1 ∧ g=0 ∧ v=9 ∧ w=z))) ∨
  (c=1 ∧ d=0 ∧ b=0 ∧ g=0 ∧ v=7 ∧ w=2+4*a+2*e+z) ∨
  (c=1 ∧ d=1 ∧ a=0 ∧ b=0 ∧ g=0 ∧ v=7 ∧ w=10+2*e+z)

theorem outer_sixth_small_columns
    (b g y z v : Nat) (hb : b<2) (hg : g<2)
    (hy : y=11)
    (hz : z=(y+1)%10+(y+b)%10)
    (hv : v=(z+1)%10+(z+g)%10)
    (hraw : v=7 ∨ v=8 ∨ v=9 ∨ v=16 ∨ v=17 ∨ v=18) :
    z=3+b ∧ v=7+2*b+g ∧ b+g≤1 ∧
      (v=7 ∨ v=8 ∨ v=9) := by
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
  rcases (show g=0 ∨ g=1 by omega) with rfl | rfl <;>
  subst y <;>
  simp only [Nat.reduceAdd, Nat.reduceMod] at hz
  all_goals
    subst z
    simp only [Nat.reduceAdd, Nat.reduceMod] at hv
    subst v
    first | decide +kernel | omega

theorem outer_seventh_correlated_cases
    (c d a b g e z y x v w : Nat)
    (hc : c<2) (hd : d<2) (ha : a<2)
    (hb : b<2) (hg : g<2) (he : e<2) (hz : z<2)
    (hsmall : b+g≤1)
    (hv : v=7+2*b+g)
    (hc0 : c=0 → a=1)
    (hcd : c=1 → d=1 → a=0)
    (hy : y=(9+c+c*d)%10+(9+c+c*d+a)%10)
    (hby : (y+e)/10=b)
    (hx : x=(y+1)%10+(y+e)%10)
    (hgx : (x+z)/10=g)
    (hw : w=x%10+(x+z)%10) :
    HNineOuterSeventhCases c d a b g e z v w := by
  have hports :
      (c=0 ∧ d=0 ∧ a=1) ∨
      (c=0 ∧ d=1 ∧ a=1) ∨
      (c=1 ∧ d=0 ∧ a=0) ∨
      (c=1 ∧ d=0 ∧ a=1) ∨
      (c=1 ∧ d=1 ∧ a=0) := by
    have hcCases : c=0 ∨ c=1 := by omega
    have hdCases : d=0 ∨ d=1 := by omega
    have haCases : a=0 ∨ a=1 := by omega
    rcases hcCases with hcZero | hcOne
    · have haOne := hc0 hcZero
      rcases hdCases with hdZero | hdOne
      · exact Or.inl ⟨hcZero,hdZero,haOne⟩
      · exact Or.inr (Or.inl ⟨hcZero,hdOne,haOne⟩)
    · rcases hdCases with hdZero | hdOne
      · rcases haCases with haZero | haOne
        · exact Or.inr (Or.inr (Or.inl ⟨hcOne,hdZero,haZero⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcOne,hdZero,haOne⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hcOne,hdOne,hcd hcOne hdOne⟩)))
  rcases hports with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
  rcases (show g=0 ∨ g=1 by omega) with rfl | rfl <;>
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;>
  rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod] at hy
    subst y
    simp only [Nat.reduceAdd, Nat.reduceMod] at hx
    subst x
    subst v
    subst w
    unfold HNineOuterSeventhCases
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv] at * <;>
      first | decide +kernel | omega

#print axioms outer_sixth_small_columns
#print axioms outer_seventh_correlated_cases

end Actual196C2BOneHNineOuterSeventhScalar
