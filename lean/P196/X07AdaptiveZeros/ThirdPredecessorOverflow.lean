import P196.X07AdaptiveZeros.ThirdPredecessorRoute
import P196.X07AdaptiveZeros.ThirdPredecessorOverflowFinite

/-!
Classification of the remaining zero-containing third-predecessor branch.
All carry ports in the finite nine-prefix certificate are identified with
one actual complete word.  Its physical central parity forces an odd target
parameter.  The N35 ordinary-image witness is compatible with this result:
even off-centre coefficients may be nine as well as eighteen.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

namespace RegularOverflowInverse

/-- Complete-word carry lift of the six-state nine-prefix inverse. -/
theorem actual_regular_nine_prefix (q : Nat → Nat) (L s : Nat)
    (ha : Admissible L q) (hs : 1≤s) (hsL : s<L)
    (hg : carry q L=1) (houter : q 0=18)
    (hn : ∀ i, 1≤i → i<s → nextColumns q L i=9) :
    ∀ i, i<s → RegularNineState (i%2) (q i) (carry q (i+1))
      (carry q (L-1-i)) := by
  intro i
  induction i with
  | zero =>
      intro hi
      have hc : carry q 1=1 := by
        change (q 0+0)/10=1
        rw [houter]
      change RegularNineState 0 (q 0) (carry q 1) (carry q (L-1))
      rw [houter,hc]
      exact regular_nine_start _ (carry_bounded q L ha.2.2.1 (L-1) (by omega))
  | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have ht := folded_carry_transition q L (i+1) (by omega) ha.2.2.2.1
      have hhigh : carry q (L-1-i)=
          (q (i+1)+carry q (L-1-(i+1)))/10 := by
        simpa only [show L-(i+1)=L-1-i by omega] using ht.2
      have he := folded_emission_overflow q L (i+1) (by omega) hg
      have hd := folded_delay_update q L i (by omega) ha.2.2.2.1
      rw [hd] at he
      have hnine := regular_nine_step (i%2) (q i) (carry q (i+1))
        (carry q (L-1-i)) (q (i+1)) (carry q (L-1-(i+1))) hprev
        (ha.2.2.1 (i+1) (by omega))
        (carry_bounded q L ha.2.2.1 (L-1-(i+1)) (by omega))
        hhigh (he.symm.trans (hn (i+1) (by omega) hi))
      rw [regular_nine_parity_step i,ht.1]
      exact hnine

/-- The actual odd-width midpoint closes only at the eighteen state.
Reflection gives the exact parity-dependent coefficient alternatives. -/
theorem source_regular_nine_overflow_classification (q : Nat → Nat) (L s : Nat)
    (ha : Admissible L q) (hs : 2≤s) (hL : L=2*s+1)
    (hg : carry q L=1) (houter : q 0=18)
    (hn : ∀ i, 1≤i → i<s → nextColumns q L i=9)
    (hcentre : nextColumns q L s=18) :
    s%2=1 ∧ q s=18 ∧
      ∀ i, i<L → i≠s →
        (i%2=0 ∧ (q i=9 ∨ q i=18)) ∨
        (i%2=1 ∧ (q i=0 ∨ q i=9)) := by
  have hprefix := actual_regular_nine_prefix q L s ha (by omega) (by omega)
    hg houter hn
  have hlast := hprefix (s-1) (by omega)
  rw [show s-1+1=s by omega,show L-1-(s-1)=L-s by omega] at hlast
  have hp := ha.2.2.2.2 s (by omega) (by omega)
  have hcarry : carry q (L-s)=(q s+carry q s)/10 := by
    rw [hL]
    exact odd_center_carry q s
  have he := folded_emission_overflow q L s (by omega) hg
  have hd := folded_delay_update q L (s-1) (by omega) ha.2.2.2.1
  rw [show s-1+1=s by omega,show L-1-(s-1)=L-s by omega] at hd
  rw [hd] at he
  have hc := regular_nine_centre ((s-1)%2) (q (s-1)) (carry q s)
    (carry q (L-s)) (q s) hlast (ha.2.2.1 s (by omega)) hp
    hcarry (he.symm.trans hcentre)
  refine ⟨by omega,hc.2.2.2.2,?_⟩
  intro i hi hic
  by_cases hlow : i<s
  · exact regular_nine_state_columns (i%2) (q i) (carry q (i+1))
      (carry q (L-1-i)) (hprefix i hlow)
  · have hm : L-1-i<s := by omega
    have hpar : i%2=(L-1-i)%2 := by omega
    rw [ha.2.2.2.1 i hi,hpar]
    exact regular_nine_state_columns ((L-1-i)%2) (q (L-1-i))
      (carry q ((L-1-i)+1)) (carry q (L-1-(L-1-i)))
      (hprefix (L-1-i) hm)

end RegularOverflowInverse
open RegularOverflowInverse

/-- The zero-containing third-ancestor branch has an odd target parameter
and the complete parity profile above.  A preceding ordinary step is allowed. -/
theorem regular_three_predecessor_zero_classification
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s)
    (he : Lychrel196.step (Lychrel196.step (Lychrel196.step n))=val 10 (W 10 s))
    (hz : ∃ i, i<L ∧ q i=0) :
    L=2*s+1 ∧ s%2=1 ∧ q s=18 ∧
      ∀ i, i<L → i≠s →
        (i%2=0 ∧ (q i=9 ∨ q i=18)) ∨
        (i%2=1 ∧ (q i=0 ∨ q i=9)) := by
  have ht := regular_three_predecessor_zero_forces_overflow n L s d q hc hrep hs he hz
  have ha := NormalizationBridge.admissible_congr L (DecimalDigits.columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hc) hrep
  obtain ⟨e,hcNext,hrepNext⟩ := representation_next n d q L hc hrep
  obtain ⟨hwidth,hshape⟩ := regular_two_predecessor_model_shape_overflow
    (Lychrel196.step n) (nextWidth q L) s e (nextColumns q L)
    hcNext hrepNext hs ht.2.1 he
  have hL := ht.2.2.2.1
  have hn : ∀ i, 1≤i → i<s → nextColumns q L i=9 := by
    intro i hi0 hi
    rw [hshape i (by omega),if_neg (by omega)]
  have hm : nextColumns q L s=18 := by
    rw [hshape s (by omega),if_pos (Or.inl rfl)]
  exact ⟨hL,source_regular_nine_overflow_classification q L s ha hs hL
    ht.1 ht.2.2.2.2.1 hn hm⟩

/-- Every coefficient in this branch is a multiple of nine, and a zero
can only occupy an odd index in the complete physical source word. -/
theorem regular_three_predecessor_zero_columns
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s)
    (he : Lychrel196.step (Lychrel196.step (Lychrel196.step n))=val 10 (W 10 s))
    (hz : ∃ i, i<L ∧ q i=0) :
    ∀ i, i<L → q i%9=0 ∧ (q i=0 → i%2=1) := by
  obtain ⟨hL,hsOdd,hmid,hprofile⟩ := regular_three_predecessor_zero_classification
    n L s d q hc hrep hs he hz
  intro i hi
  by_cases hic : i=s
  · rw [hic,hmid]
    decide
  · have hp := hprofile i hi hic
    omega

/-- Even regular target parameters have positive paired columns three
actual additions back, with no growth-word premise. -/
theorem regular_three_predecessor_model_positive_even_target
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s) (hseven : s%2=0)
    (he : Lychrel196.step (Lychrel196.step (Lychrel196.step n))=val 10 (W 10 s)) :
    ∀ i, i<L → 0<q i := by
  intro i hi
  by_cases hp : 0<q i
  · exact hp
  · have hz : q i=0 := by omega
    have hh := regular_three_predecessor_zero_classification n L s d q
      hc hrep hs he ⟨i,hi,hz⟩
    omega

#print axioms RegularOverflowInverse.actual_regular_nine_prefix
#print axioms RegularOverflowInverse.source_regular_nine_overflow_classification
#print axioms regular_three_predecessor_zero_classification
#print axioms regular_three_predecessor_zero_columns
#print axioms regular_three_predecessor_model_positive_even_target
end X07AdaptiveZeros
