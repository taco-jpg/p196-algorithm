import P196.Actual196NongrowthAdjacency.C01FinalRowHistory
import P196.Direct196Overflow.BTenThirteenSixFifteenRestriction
import P196.Actual196TwoFourteenPZeroAOneBandPZeroRestriction

/-! SOURCE_ONLY_UNCOMPILED. Reuse of the existing 10136/15 restriction and
accepted CP162 [10,4,15,8] exclusion. No duplicate proof of either supplier.
The original final-family predicate is retained before the stricter cases. -/
namespace P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.C01FinalRowHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem second_thirteen_guard
    (t W b v : Nat) (d : Nat → Nat) (hb : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[10,13,6+9*b,v]) :
    b=1 ∧ 17≤v := by
  have three := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (columnSum d W) 3=[10,13,6+9*b] at three
  obtain ⟨bOne,lower⟩ :=
    Direct196Overflow.BTenThirteenSixFifteenRestriction.actual_ten_thirteen_six_fifteen_restriction
      t W b d hb can three
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change columnSum d W 3=v at fourth
  exact ⟨bOne,by omega⟩

def RestrictedFinalGrowingSources (q : Nat → Nat) : Prop :=
  FinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ a b r, a<2 ∧ b<2 ∧ r<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))

theorem actual_final_family_restriction
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (families : FinalGrowingSources (columnSum d W)) :
    RestrictedFinalGrowingSources (columnSum d W) := by
  have retained := families
  refine ⟨retained,?_⟩
  rcases families with zero | nine
  · obtain ⟨a,b,c,r,ha,hb,hc,hr,word⟩ := zero
    have four := congrArg (fun xs : List Nat => xs.take 4) word
    change wordPrefix (columnSum d W) 4=[10,4+9*a,6+9*b,8+9*c] at four
    have highGuard : a=1 → b=1 ∧ c=1 := by
      intro aOne
      have selected := four
      rw [aOne] at selected
      change wordPrefix (columnSum d W) 4=[10,13,6+9*b,8+9*c] at selected
      have guard := second_thirteen_guard t W b (8+9*c) d hb can selected
      exact ⟨guard.1,by omega⟩
    have order : a≤b := by
      rcases (show a=0 ∨ a=1 by omega) with aZero | aOne
      · omega
      · have forced := highGuard aOne
        omega
    rcases (show c=0 ∨ c=1 by omega) with cZero | cOne
    · have aZero : a=0 := by
        apply Decidable.byContradiction
        intro notZero
        have forced := highGuard (by omega)
        omega
      have bZero : b=0 := by
        apply Decidable.byContradiction
        intro notZero
        have bOne : b=1 := by omega
        have selected := four
        rw [aZero,bOne,cZero] at selected
        change wordPrefix (columnSum d W) 4=[10,4,15,8] at selected
        exact Actual196TwoFourteenPZeroAOne.actual_ten_four_fifteen_eight_impossible
          t W d room can selected
      apply Or.inl
      refine ⟨r,hr,?_⟩
      rw [aZero,bZero,cZero] at word
      exact word
    · apply Or.inr
      apply Or.inl
      refine ⟨a,b,r,ha,hb,hr,order,?_⟩
      rw [cOne] at word
      exact word
  · obtain ⟨a,b,ha,hb,word⟩ := nine
    have order : a≤b := by
      rcases (show a=0 ∨ a=1 by omega) with aZero | aOne
      · omega
      · have four := congrArg (fun xs : List Nat => xs.take 4) word
        change wordPrefix (columnSum d W) 4=[10,4+9*a,6+9*b,17] at four
        rw [aOne] at four
        change wordPrefix (columnSum d W) 4=[10,13,6+9*b,17] at four
        have guard := second_thirteen_guard t W b 17 d hb can four
        omega
    exact Or.inr (Or.inr ⟨a,b,ha,hb,order,word⟩)

theorem restricted_final_family_forget
    (q : Nat → Nat) (history : RestrictedFinalGrowingSources q) :
    FinalGrowingSources q := history.1

#print axioms actual_final_family_restriction
#print axioms restricted_final_family_forget
end P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction
