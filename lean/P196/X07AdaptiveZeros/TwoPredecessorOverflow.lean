import P196.X07AdaptiveZeros.RegularPredecessorShape
import P196.X07AdaptiveZeros.TwoPredecessor

/-!
UNVERIFIED RESEARCH DRAFT.  Positivity of the overflow branch two steps
before a regular return.  The complete first-predecessor shape is imported;
only its low prefix 10,9,...,9,8 is needed.  Every carry below belongs to the
actual complete source word.  The overflow branch is possible and is not
excluded: the conclusion is positivity of all source paired coefficients.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_predecessor_word_low_prefix (s : Nat) (hs : 2≤s) :
    digitAt (regularPredecessorWord s) 0=10 ∧
    (∀ i, 1≤i → i<s → digitAt (regularPredecessorWord s) i=9) ∧
    digitAt (regularPredecessorWord s) s=8 := by
  refine ⟨?_,?_,?_⟩
  · rw [regular_predecessor_word_shape]
    rfl
  · intro i hlo hhi
    by_cases hi1 : i=1
    · rw [hi1,regular_predecessor_word_shape]
      rfl
    · rw [regular_predecessor_word_shape]
      rw [digitAt_append_right [10,9] _ i (by simp; omega)]
      simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
      rw [digitAt_append_left (List.replicate (s-2) 9) _ (i-2) (by simp; omega)]
      exact digitAt_replicate (s-2) 9 (i-2) (by omega)
  · rw [regular_predecessor_word_shape]
    rw [digitAt_append_right [10,9] _ s (by simp; omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (s-2) 9) _ (s-2) (by simp)]
    simp only [List.length_replicate,Nat.sub_self]
    rfl

/-- The complete actual-carry chain underlying the overflow predecessor
positivity argument, exposed for exact full-row classification. -/
theorem regular_prefix_overflow_chain (q : Nat → Nat) (L s : Nat)
    (ha : Admissible L q) (hs : 2≤s) (hL : L=2*s+2)
    (hg : carry q L=1) (hzero : nextColumns q L 0=10)
    (hnines : ∀ i, 1≤i → i<s → nextColumns q L i=9) :
    ∀ i, i<s → q i=9 ∧ carry q (i+1)=0 ∧ carry q (L-i)=1 := by
  intro i
  induction i with
  | zero =>
      intro hi
      have he := next_column_overflow_outer q L ha.1 hg
      rw [hzero] at he
      have hb := ha.2.2.1 0 ha.1
      refine ⟨by omega,?_,?_⟩
      · change carry q 1=0
        omega
      · simpa only [Nat.sub_zero] using hg
  | succ i ih =>
      intro hi
      obtain ⟨hq,hlo,hhi⟩ := ih (by omega)
      have ht := (folded_carry_transition q L i (by omega) ha.2.2.2.1).2
      have hb := carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
      rw [hq,hhi] at ht
      have hidx : L-1-i=L-(i+1) := by omega
      rw [hidx] at ht hb
      have hinner : carry q (L-(i+1))=1 := by omega
      have he := next_column_overflow_interior q L (i+1)
        (by omega) (by omega) ha.2.2.2.1 hg
      rw [hnines (i+1) (by omega) hi,
        show i+1-1=i by omega,hq,hlo,hinner,
        show L-(i+1)+1=L-i by omega,hhi] at he
      have hqBound := ha.2.2.1 (i+1) (by omega)
      exact ⟨by omega,by omega,hinner⟩

/-- A physical overflow to the specified low prefix forces source nines
up to the two central positions.  The central coefficient is at least eight;
source reflection therefore supplies positivity on the complete old word. -/
theorem source_positive_of_regular_prefix_overflow (q : Nat → Nat) (L s : Nat)
    (ha : Admissible L q) (hs : 2≤s) (hL : L=2*s+2)
    (hg : carry q L=1) (hzero : nextColumns q L 0=10)
    (hnines : ∀ i, 1≤i → i<s → nextColumns q L i=9)
    (hcentre : nextColumns q L s=8) :
    ∀ i, i<L → 0<q i := by
  have chain := regular_prefix_overflow_chain q L s ha hs hL hg hzero hnines
  obtain ⟨hprev,hloPrev,hhiPrev⟩ := chain (s-1) (by omega)
  have hlo : carry q s=0 := by
    simpa only [show s-1+1=s by omega] using hloPrev
  have hhi : carry q (L-s+1)=1 := by
    simpa only [show L-(s-1)=L-s+1 by omega] using hhiPrev
  have ht := (folded_carry_transition q L (s-1) (by omega) ha.2.2.2.1).2
  have hb := carry_bounded q L ha.2.2.1 (L-1-(s-1)) (by omega)
  rw [hprev,hhiPrev] at ht
  rw [show L-1-(s-1)=L-s by omega] at ht hb
  have hinner : carry q (L-s)=1 := by omega
  have he := next_column_overflow_interior q L s (by omega) (by omega)
    ha.2.2.2.1 hg
  rw [hcentre,hprev,hlo,hinner,hhi] at he
  have hmidPositive : 0<q s := by omega
  intro i hi
  by_cases hlow : i<s
  · have hq := (chain i hlow).1
    omega
  · by_cases hmiddle : i=s
    · rw [hmiddle]
      exact hmidPositive
    · rw [ha.2.2.2.1 i hi]
      by_cases hmirrored : L-1-i<s
      · have hq := (chain (L-1-i) hmirrored).1
        omega
      · rw [show L-1-i=s by omega]
        exact hmidPositive

/-- The generic carry argument is applied to a true two-step ordinary
predecessor via canonical preservation and the exact complete target shape. -/
theorem regular_two_predecessor_model_positive_overflow
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s) (hg : carry q L=1)
    (he : Lychrel196.step (Lychrel196.step n)=val 10 (W 10 s)) :
    ∀ i, i<L → 0<q i := by
  have ha := NormalizationBridge.admissible_congr L (DecimalDigits.columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hc) hrep
  obtain ⟨e,hcNext,hrepNext⟩ := representation_next n d q L hc hrep
  obtain ⟨hwidth,hshape⟩ := regular_predecessor_model_shape (Lychrel196.step n)
    (nextWidth q L) s e (nextColumns q L) hcNext hrepNext hs he
  have hnextWidth : nextWidth q L=L+1 := by simp [nextWidth,hg]
  have hL : L=2*s+2 := by omega
  obtain ⟨hzero,hnines,hcentre⟩ := regular_predecessor_word_low_prefix s hs
  have hz : nextColumns q L 0=10 :=
    (hshape 0 (by omega)).trans hzero
  have hn : ∀ i, 1≤i → i<s → nextColumns q L i=9 := by
    intro i hlo hhi
    exact (hshape i (by omega)).trans (hnines i hlo hhi)
  have hm : nextColumns q L s=8 :=
    (hshape s (by omega)).trans hcentre
  exact source_positive_of_regular_prefix_overflow q L s ha hs hL hg hz hn hm

/-- Positivity holds two actual additions before every regular target,
including both possible first-step overflow branches. -/
theorem regular_two_predecessor_model_positive
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s)
    (he : Lychrel196.step (Lychrel196.step n)=val 10 (W 10 s)) :
    ∀ i, i<L → 0<q i := by
  by_cases hg : carry q L=0
  · exact regular_two_predecessor_model_positive_no_overflow n L s d q hc hrep hs hg he
  · have ha := NormalizationBridge.admissible_congr L (DecimalDigits.columnSum d L) q
      (NormalizationBridge.canonical_admissible n d L hc) hrep
    have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    exact regular_two_predecessor_model_positive_overflow n L s d q hc hrep hs
      (by omega) he

#print axioms regular_predecessor_word_low_prefix
#print axioms regular_prefix_overflow_chain
#print axioms source_positive_of_regular_prefix_overflow
#print axioms regular_two_predecessor_model_positive_overflow
#print axioms regular_two_predecessor_model_positive
end X07AdaptiveZeros
