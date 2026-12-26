import P196.Periodic.Centres.CentreEndpointDensity.Phases
import P196.Periodic.Centres.CentreEndpointDensity.UpperPhysical

/-! Exact computed cuts of literal endpoint cycles for the quarter-clock bridge. -/
namespace CentreEndpointDensity.UpperActual
open PaperCentreEndpoints DecimalDigits FoldedDecimal OverflowCarryNormalization
open UpperCore UpperPhysical

def cut (q : Nat → Nat) (L i : Nat) : Label :=
  ⟨carry q i, carry q (L - i), extended q L (L - i)⟩

theorem cut_valid (q : Nat → Nat) (L i : Nat) (ha : Admissible L q) (hi : i ≤ L) :
    PointValid (cut q L i) := by
  refine ⟨carry_bounded q L ha.2.2.1 i hi,
    carry_bounded q L ha.2.2.1 (L-i) (by omega), ?_⟩
  change extended q L (L-i) ≤ 9
  unfold extended
  split
  · exact output_bounded _ _
  · have hh := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    omega

theorem cut_root (q : Nat → Nat) (L : Nat) :
    cut q L 0 = ⟨0, carry q L, carry q L⟩ := by
  simp [cut, carry, extended]

theorem cut_congr (q r : Nat → Nat) (L i : Nat)
    (he : ∀ j, j < L → q j = r j) (hi : i ≤ L) :
    cut q L i = cut r L i := by
  unfold cut
  rw [carry_congr_upto q r L he i hi,
    carry_congr_upto q r L he (L-i) (by omega), extended_congr_upto q r L he]

theorem cut_step (q : Nat → Nat) (L i : Nat) (ha : Admissible L q) (hi : i < L) :
    PointStep (carry q L) (q i) (nextColumns q L i) (cut q L i) (cut q L (i+1)) := by
  have ht := folded_carry_transition q L i hi ha.2.2.2.1
  have hd := folded_delay_update q L i hi ha.2.2.2.1
  have he : L-(i+1) = L-1-i := by omega
  refine ⟨ht.1, ?_, ?_, ?_⟩
  · simpa only [cut, he] using ht.2
  · simpa only [cut, he] using hd
  · change nextColumns q L i =
      (q i + carry q i)%10 +
        (if carry q L=0 then (q i+carry q (L-(i+1)))%10 else extended q L (L-i))
    rw [he]
    by_cases hg : carry q L=0
    · rw [if_pos hg]
      exact folded_emission_no_overflow q L i hi ha.2.2.2.1 hg
    · rw [if_neg hg]
      have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
      exact folded_emission_overflow q L i hi (by omega)

theorem word_center_cut (K : Nat) (s : State) (k : Nat)
    (hs : PaperCentreEndpoints.Valid K s) (hk : 3 ≤ k) :
    cut (columnSum (word K s k) (width K k)) (width K k) (K+1) =
      ⟨middleCarry s.digit, middleCarry s.digit, digitNext s.digit⟩ := by
  let q := columnSum (word K s k) (width K k)
  let L := width K k
  have hl : carry q (K+1) = middleCarry s.digit :=
    actual_middle_carry K s k K hs (by omega) (by omega)
  have hind : L-(K+1) = (K+k-2)+1 := by dsimp [L, width]; omega
  have hr : carry q (L-(K+1)) = middleCarry s.digit := by
    rw [hind]
    exact actual_middle_carry K s k (K+k-2) hs (by omega) (by omega)
  have hm : K ≤ L-(K+1) ∧ L-(K+1) < K+k := by dsimp [L, width]; omega
  have hlit : L-(K+1) < L := by dsimp [L, width]; omega
  have hz : extended q L (L-(K+1)) = digitNext s.digit := by
    rw [extended, if_pos hlit, output, hr]
    dsimp only [q]
    rw [word_middle_column K s k (L-(K+1)) hm.1 hm.2]
    exact central_steady s.digit hs.2.2.1
  change cut q L (K+1) = _
  unfold cut
  rw [hl,hr,hz]

def columns (K p : Nat) (s : Nat → State) (t : Nat) : Nat → Nat :=
  (iterPairs (initialColumns K (s 0) 3) (width K 3) t).2

def span (K p : Nat) (s : Nat → State) (t : Nat) : Nat :=
  (iterPairs (initialColumns K (s 0) 3) (width K 3) t).1

def cycleCut (K p : Nat) (s : Nat → State) (i t : Nat) : Label :=
  cut (columns K p s t) (span K p s t) i

theorem cycle_admissible (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (t : Nat) :
    Admissible (span K p s t) (columns K p s t) := by
  apply CarryHistory.iterPairs_admissible
  exact NormalizationBridge.canonical_admissible
    (number K (s 0) 3) (word K (s 0) 3) (width K 3)
    (word_canonical K (s 0) 3 hK (hc.2 0 hc.1).1)

theorem cycle_span (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (t : Nat) :
    K+2 < span K p s t := by
  have hh := (iterated_columns K p s 3 t hK hc).1
  change span K p s t = _ at hh
  unfold width at hh
  omega

theorem cycle_column (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (i t : Nat) (hi : i ≤ K+1) :
    columns K p s t i = endpointColumn K (phase p s t) i := by
  have hh := iterated_columns K p s 3 t hK hc
  change (iterPairs (initialColumns K (s 0) 3) (width K 3) t).2 i = _
  rw [hh.2 i (by unfold width; omega), word_endpoint_column K _ _ i (by omega)]

theorem cycle_column_bounded (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (i t : Nat) (hi : i ≤ K+1) :
    endpointColumn K (phase p s t) i ≤ 18 := by
  have ha := cycle_admissible K p s hK hc t
  have hw := cycle_span K p s hK hc t
  rw [←cycle_column K p s hK hc i t hi]
  exact ha.2.2.1 i (by omega)

theorem cycle_column_period (K p : Nat) (s : Nat → State) (i t : Nat) :
    endpointColumn K (phase p s (t+p)) i = endpointColumn K (phase p s t) i := by
  rw [phase_shift]

theorem cycle_cut_valid (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (i t : Nat) (hi : i ≤ K+1) :
    PointValid (cycleCut K p s i t) := by
  have hw := cycle_span K p s hK hc t
  exact cut_valid _ _ _ (cycle_admissible K p s hK hc t) (by omega)

theorem cycle_cut_root (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (t : Nat) :
    cycleCut K p s 0 t = ⟨0,gain K (phase p s t),gain K (phase p s t)⟩ := by
  unfold cycleCut
  rw [cut_root]
  have hh := iterated_clock K p s 3 t hK hc
  change carry (columns K p s t) (span K p s t) = _ at hh
  rw [hh]

theorem cycle_cut_step (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (i t : Nat) (hi : i ≤ K) :
    PointStep (gain K (phase p s t))
      (endpointColumn K (phase p s t) i) (endpointColumn K (phase p s (t+1)) i)
      (cycleCut K p s i t) (cycleCut K p s (i+1) t) := by
  have hw := cycle_span K p s hK hc t
  have hh := cut_step (columns K p s t) (span K p s t) i
    (cycle_admissible K p s hK hc t) (by omega)
  have hn : nextColumns (columns K p s t) (span K p s t) i = columns K p s (t+1) i := rfl
  have hg := iterated_clock K p s 3 t hK hc
  change carry (columns K p s t) (span K p s t) = _ at hg
  rw [hn, hg, cycle_column K p s hK hc i t (by omega),
    cycle_column K p s hK hc i (t+1) (by omega)] at hh
  exact hh

theorem cycle_center_cut (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (t : Nat) :
    cycleCut K p s (K+1) t =
      ⟨middleCarry (phase p s t).digit, middleCarry (phase p s t).digit,
        digitNext (phase p s t).digit⟩ := by
  have hh := iterated_columns K p s 3 t hK hc
  change span K p s t = _ ∧ _ at hh
  unfold cycleCut
  rw [hh.1]
  dsimp only [columns]
  rw [cut_congr _ _ _ _ hh.2 (by unfold width; omega)]
  exact word_center_cut K (phase p s t) (3+growth K p s t)
    (cycle_phase_valid K p s hc t) (by omega)

end CentreEndpointDensity.UpperActual
