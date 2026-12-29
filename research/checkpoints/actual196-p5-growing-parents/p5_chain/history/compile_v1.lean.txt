import P5GrowingWidthBounds
import P196.Direct196Nongrowth.FourteenNineFiveQParents

/-! The checked P-to-Q and Q-to-R profiles composed on three SAME supplied
canonical orbit rows. The incoming Q-to-P growth assumption is explicit;
no age-based forcing theorem or replacement witness is used. -/
namespace P196.Direct196Nongrowth.P5GrowingThreeRowChain
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
open P196.Direct196Nongrowth.FourteenNineFiveQParents
set_option autoImplicit false
set_option Elab.async false

def QTarget (q : Nat → Nat) : Prop :=
  q 0=14 ∧ q 1=9 ∧ q 2=5 ∧ TailCase (q 3) (q 4)

/-- The actual Q coefficients in the growing profile satisfy the exact
three-case input contract of the checked Q-to-R classifier. -/
theorem growing_profile_q_target (q : Nat → Nat) (N z : Nat)
    (hProfile : GrowingProfile q N z) : QTarget q := by
  rcases hProfile with ⟨_,h0,h1,h2,_,_,_,_,_,_,_,_,hCases⟩
  refine ⟨h0,h1,h2,?_⟩
  change (q 3=4 ∧ (q 4=9 ∨ q 4=18)) ∨ (q 3=13 ∧ q 4=18)
  rcases hCases with ⟨_,hLow | hMid | hHigh⟩ | hFourteen
  · exact Or.inl ⟨hLow.1,Or.inl hLow.2.1⟩
  · exact Or.inl ⟨hMid.1,Or.inr hMid.2.1⟩
  · exact Or.inr ⟨hHigh.1,hHigh.2.1⟩
  · exact Or.inl ⟨hFourteen.2.1,Or.inl hFourteen.2.2.1⟩

/-- Both complete normalized maps and both complete carry profiles are
retained on the identical supplied intermediate Q row. -/
theorem canonical_growing_p_five_three_row_chain
    (n t : Nat) (ht : 2≤t) (r q p : Nat → Nat) (M N L z : Nat)
    (hr : Canonical (orbit n (t-2)) r M)
    (hq : Canonical (orbit n (t-1)) q N)
    (hp : Canonical (orbit n t) p L)
    (hL : 5≤L) (hz : z=13 ∨ z=14)
    (hGrow : carry (columnSum q N) N=1)
    (hWord : columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) :
    10≤L ∧ 9≤N ∧ M=N ∧ N+1=L ∧
    (z=14 → 12≤L ∧ 11≤N) ∧
    (columnSum q N 4=9 → 11≤L ∧ 10≤N) ∧
    nextWidth (columnSum q N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i) ∧
    GrowingProfile (columnSum q N) N z ∧ QTarget (columnSum q N) ∧
    nextWidth (columnSum r M) M=N ∧
    (∀ i, i<N → nextColumns (columnSum r M) M i=columnSum q N i) ∧
    NongrowingProfile (columnSum r M) M (columnSum q N 3) (columnSum q N 4) := by
  obtain ⟨hL10,hN9,hFourteen,hNine,hNL,hNextQP,hMapQP,hQProfile⟩ :=
    canonical_supplied_growing_width_bounds n t (by omega) q p N L z
      hq hp hL hz hGrow hWord
  have hTarget := growing_profile_q_target (columnSum q N) N z hQProfile
  have hTime : t-1-1=t-2 := by omega
  have hrPrevious : Canonical (orbit n ((t-1)-1)) r M := by
    simpa only [hTime] using hr
  obtain ⟨_,hMN,hNextRQ,hMapRQ,hRProfile⟩ :=
    canonical_fourteen_nine_five_r_parents n (t-1) (by omega) r q M N
      (columnSum q N 3) (columnSum q N 4) hrPrevious hq (by omega)
      hTarget.2.2.2 ⟨hTarget.1,hTarget.2.1,hTarget.2.2.1,rfl,rfl⟩
  exact ⟨hL10,hN9,hMN,hNL,hFourteen,hNine,hNextQP,hMapQP,hQProfile,hTarget,
    hNextRQ,hMapRQ,hRProfile⟩

#print axioms QTarget
#print axioms growing_profile_q_target
#print axioms canonical_growing_p_five_three_row_chain
end P196.Direct196Nongrowth.P5GrowingThreeRowChain
