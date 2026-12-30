import P196.NeutralNineCap.AlternatingOverflowPrefixChanges
import P196.NeutralNineCap.AlternatingOverflowExactWidth

/-! Repeated six-position coefficient variation in one original
alternating history. No run-count, stable-band, cap or return premise. -/
namespace NeutralNineCap.AlternatingOverflowSixChanges
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowPrefixChanges
open NeutralNineCap.AlternatingOverflowExactWidth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def SixChangeIndices (W : Nat) (q : Nat→Nat) : Prop :=
  ∃ a b c d e f : Nat,
    a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f+1<W ∧
    q a≠q (a+1) ∧ q b≠q (b+1) ∧ q c≠q (c+1) ∧
    q d≠q (d+1) ∧ q e≠q (e+1) ∧ q f≠q (f+1)

/-- Symmetry reflects the three displayed changes into three disjoint
changes at the opposite end of the SAME complete coefficient row. -/
theorem three_prefix_changes_give_six
    (W : Nat) (q : Nat→Nat) (hAd : Admissible W q)
    (hW : 7≤W) (hc : ThreePrefixChanges q) :
    SixChangeIndices W q := by
  have h0 : q (W-1)=q 0 := by
    simpa only [Nat.sub_zero] using (hAd.2.2.2.1 0 (by omega)).symm
  have h1 : q (W-2)=q 1 := by
    simpa only [show W-1-1=W-2 by omega] using (hAd.2.2.2.1 1 (by omega)).symm
  have h2 : q (W-3)=q 2 := by
    simpa only [show W-1-2=W-3 by omega] using (hAd.2.2.2.1 2 (by omega)).symm
  have h3 : q (W-4)=q 3 := by
    simpa only [show W-1-3=W-4 by omega] using (hAd.2.2.2.1 3 (by omega)).symm
  have e3 : W-4+1=W-3 := by omega
  have e2 : W-3+1=W-2 := by omega
  have e1 : W-2+1=W-1 := by omega
  unfold ThreePrefixChanges at hc
  refine ⟨0,1,2,W-4,W-3,W-2,?_⟩
  simp only [Nat.reduceAdd,e3,e2,e1]
  omega

/-- Every block of five successive even rows from original time16
contains at least six distinct adjacent-change positions. No alternating
actual196 entry or complete physical invariant is asserted. -/
theorem infinite_alternation_repeated_six_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (n : Nat) (hn : 7≤n) :
    ∃ j, j≤4 ∧
      SixChangeIndices (iterPairs q L (2*((n+j)+1))).1
        (iterPairs q L (2*((n+j)+1))).2 := by
  obtain ⟨j,hj,hc⟩:=infinite_alternation_repeated_three_prefix_changes
    L q hAd hclock n hn
  have hw:=infinite_alternation_even_width L q hAd hclock (n+j) (by omega)
  have had:=CarryHistory.iterPairs_admissible q L (2*((n+j)+1)) hAd
  exact ⟨j,hj,three_prefix_changes_give_six _ _ had (by omega) hc⟩

#print axioms three_prefix_changes_give_six
#print axioms infinite_alternation_repeated_six_changes
end NeutralNineCap.AlternatingOverflowSixChanges
