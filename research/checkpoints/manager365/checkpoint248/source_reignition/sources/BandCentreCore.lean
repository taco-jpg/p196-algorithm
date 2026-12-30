import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore

/-!
Finite symmetric completion of the frozen local cycle requires a genuine exit.
S/P/Q retain width K, while Z/Y retain width K+1. Both reset preludes are
covered by the same ten-cut interface; no phase or original source port is
discarded. This is a necessary global centre condition, not an order theorem.
SOURCE_ONLY_UNCOMPILED. No finite-word or actual196 witness is constructed.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore

set_option autoImplicit false
set_option Elab.async false

/-- The four frozen cycle phases; no new prefix state is introduced. -/
def cycleCut (p : Fin 4) :
    EarlierCut := witnessCut ⟨p.val, by omega⟩

/-- Every fixed cycle/prelude cut has the same Y reverse 0/1 ports. -/
theorem witness_y_ports (p : Fin 10) :
    (witnessCut p).prefix.yLow = 0 ∧
    (witnessCut p).prefix.yBack = 1 := by
  revert p
  unfold witnessCut
  decide +kernel

/-- S alone can close the two matched source phases. They are not discarded. -/
theorem cycle_source_centre_iff (p : Fin 4) :
    (cycleCut p).sourceLow = (cycleCut p).sourceBack ↔
    p.val = 0 ∨ p.val = 3 := by
  revert p
  unfold cycleCut witnessCut
  decide +kernel

/-- The existing four cycle phases all have unequal Q centre ports. -/
theorem cycle_q_centre_mismatch (p : Fin 4) :
    (cycleCut p).prefix.qLow ≠ (cycleCut p).prefix.qBack := by
  revert p
  unfold cycleCut witnessCut
  decide +kernel

/-- At an even S width, only the source-matched phases can be the actual centre cut. -/
theorem even_source_centre_phases (S P Q Z Y : Nat → Nat) (h : Nat) (p : Fin 4)
    (hCut : sameEarlierCut S P Q Z Y (2 * h) h = cycleCut p) :
    p.val = 0 ∨ p.val = 3 := by
  apply (cycle_source_centre_iff p).mp
  have hLow := congrArg (fun s : EarlierCut => s.sourceLow) hCut
  have hBack := congrArg (fun s : EarlierCut => s.sourceBack) hCut
  change carry S h = (cycleCut p).sourceLow at hLow
  change carry S (2 * h - h) = (cycleCut p).sourceBack at hBack
  exact hLow.symm.trans ((even_center_carry S h).trans hBack)

/-- The joint Q row rejects every unchanged cycle phase at an even K centre. -/
theorem even_cycle_centre_impossible (S P Q Z Y : Nat → Nat) (h : Nat) (p : Fin 4)
    (hCut : sameEarlierCut S P Q Z Y (2 * h) h = cycleCut p) :
    False := by
  apply cycle_q_centre_mismatch p
  have hLow := congrArg (fun s : EarlierCut => s.prefix.qLow) hCut
  have hBack := congrArg (fun s : EarlierCut => s.prefix.qBack) hCut
  change carry Q h = (cycleCut p).prefix.qLow at hLow
  change carry Q (2 * h - h) = (cycleCut p).prefix.qBack at hBack
  exact hLow.symm.trans ((even_center_carry Q h).trans hBack)

/-- For odd K, Y has even width K+1; none of the ten frozen cuts can meet its centre. -/
theorem odd_witness_centre_impossible (S P Q Z Y : Nat → Nat) (h : Nat) (p : Fin 10)
    (hCut : sameEarlierCut S P Q Z Y (2 * h + 1) (h + 1) = witnessCut p) :
    False := by
  have hp := witness_y_ports p
  have hLow := congrArg (fun s : EarlierCut => s.prefix.yLow) hCut
  have hBack := congrArg (fun s : EarlierCut => s.prefix.yBack) hCut
  change carry Y (h + 1) = (witnessCut p).prefix.yLow at hLow
  change carry Y ((2 * h + 1) + 1 - (h + 1)) =
    (witnessCut p).prefix.yBack at hBack
  have ix : (2 * h + 1) + 1 - (h + 1) = h + 1 := by omega
  rw [ix] at hBack
  omega

/-- For even K, the central coefficient of the odd-width Y row cannot be the frozen value9. -/
theorem odd_middle_not_nine (Y : Nat → Nat) (h : Nat) (hY : Admissible (2 * h + 1) Y) :
    Y h ≠ 9 := by
  have hEven := hY.2.2.2.2 h (by omega) (by omega)
  intro hNine
  rw [hNine] at hEven
  omega

/-- A genuine low coefficient at a reverse 0/1 cut is9 and propagates the same ports. -/
theorem reverse_low_step (Y : Nat → Nat) (L i : Nat) (hY : Admissible L Y)
    (hi : i < L) (hLow : carry Y i = 0)
    (hBack : backCarry Y L i = 1) (hSmall : Y i ≤ 9) :
    Y i = 9 ∧ carry Y (i + 1) = 0 ∧
    backCarry Y L (i + 1) = 1 := by
  have ht := folded_carry_transition Y L i hi hY.2.2.2.1
  have hb := carry_bounded Y L hY.2.2.1 (L - 1 - i) (by omega)
  have he := ht.2
  change carry Y (L - i) = 1 at hBack
  rw [hBack] at he
  have hNine : Y i = 9 := by omega
  have hInner : carry Y (L - 1 - i) = 1 := by omega
  have hf := ht.1
  rw [hNine, hLow] at hf
  have hNext : carry Y (i + 1) = 0 := by omega
  have ix : L - (i + 1) = L - 1 - i := by omega
  refine ⟨hNine, hNext, ?_⟩
  simpa only [backCarry, ix] using hInner

/-- The strip induction uses actual folded carries, not a new prefix-closure enumeration. -/
theorem reverse_low_strip (Y : Nat → Nat) (L a n : Nat) (hY : Admissible L Y)
    (hStart : carry Y a = 0 ∧ backCarry Y L a = 1)
    (hBound : a + n ≤ L)
    (hSmall : ∀ i, a ≤ i → i < a + n → Y i ≤ 9) :
    carry Y (a + n) = 0 ∧ backCarry Y L (a + n) = 1 := by
  revert hBound hSmall
  induction n with
  | zero =>
      intro _hBound _hSmall
      exact hStart
  | succ n ih =>
      intro hBound hSmall
      have hPrev : carry Y (a + n) = 0 ∧ backCarry Y L (a + n) = 1 := by
        apply ih
        · omega
        · intro i hai hin
          exact hSmall i hai (by omega)
      have hs := reverse_low_step Y L (a + n) hY (by omega)
        hPrev.1 hPrev.2 (hSmall (a + n) (by omega) (by omega))
      exact hs.2

/-- Global symmetry and the actual even/odd centre force a high before the midpoint can be crossed. -/
theorem reverse_zero_one_forces_high (Y : Nat → Nat) (L a : Nat) (hY : Admissible L Y)
    (hRoom : 2 * a ≤ L) (hLow : carry Y a = 0)
    (hBack : backCarry Y L a = 1) :
    ∃ r, a ≤ r ∧ 2 * r < L ∧ 10 ≤ Y r := by
  classical
  by_cases hHigh : ∃ r, a ≤ r ∧ 2 * r < L ∧ 10 ≤ Y r
  · exact hHigh
  · have hSmall : ∀ r, a ≤ r → 2 * r < L → Y r ≤ 9 := by
      intro r har hr
      by_cases hLarge : 10 ≤ Y r
      · exact False.elim (hHigh ⟨r, har, hr, hLarge⟩)
      · omega
    let c : Nat := L / 2
    have hFloor : 2 * c ≤ L ∧ L ≤ 2 * c + 1 := by
      dsimp [c]
      omega
    have hParity : L = 2 * c ∨ L = 2 * c + 1 := by omega
    have hac : a ≤ c := by omega
    have ix : a + (c - a) = c := by omega
    have hAt := reverse_low_strip Y L a (c - a) hY ⟨hLow, hBack⟩
      (by omega) (by
        intro i hai hic
        apply hSmall i hai
        omega)
    rw [ix] at hAt
    rcases hParity with hEven | hOdd
    · have ic : L - c = c := by omega
      change carry Y c = 0 ∧ carry Y (L - c) = 1 at hAt
      rw [ic] at hAt
      omega
    · have hs := reverse_low_step Y L c hY (by omega)
        hAt.1 hAt.2 (hSmall c hac (by omega))
      have hp := hY.2.2.2.2 c (by omega) (by omega)
      rw [hs.1] at hp
      omega

/-- Any actual row realization entering a frozen cut must leave the whole frozen cut set by a high Y. -/
theorem witness_cut_forces_exit (S P Q Z Y A : Nat → Nat) (K a : Nat) (p : Fin 10)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 2 * a ≤ K + 1)
    (hCut : sameEarlierCut S P Q Z Y K a = witnessCut p) :
    ∃ r, a ≤ r ∧ 2 * r < K + 1 ∧ 10 ≤ Y r ∧
    carry Y (r + 1) = 1 ∧
    (∀ q : Fin 10, sameEarlierCut S P Q Z Y K (r + 1) ≠ witnessCut q) := by
  have hp := witness_y_ports p
  have hLow := congrArg (fun s : EarlierCut => s.prefix.yLow) hCut
  have hBack := congrArg (fun s : EarlierCut => s.prefix.yBack) hCut
  change carry Y a = (witnessCut p).prefix.yLow at hLow
  change backCarry Y (K + 1) a = (witnessCut p).prefix.yBack at hBack
  obtain ⟨r, har, hLeft, hLarge⟩ := reverse_zero_one_forces_high Y (K + 1) a
    hRows.y_admissible hRoom (hLow.trans hp.1) (hBack.trans hp.2)
  have hr : r < K + 1 := by omega
  have hc := carry_bounded Y (K + 1) hRows.y_admissible.2.2.1 r (by omega)
  have hy := hRows.y_admissible.2.2.1 r hr
  have ht := (folded_carry_transition Y (K + 1) r hr
    hRows.y_admissible.2.2.2.1).1
  have hNext : carry Y (r + 1) = 1 := by omega
  refine ⟨r, har, hLeft, hLarge, hNext, ?_⟩
  intro q hEq
  have hq := congrArg (fun s : EarlierCut => s.prefix.yLow) hEq
  change carry Y (r + 1) = (witnessCut q).prefix.yLow at hq
  have hz := (witness_y_ports q).1
  omega

/-- Neither displayed prelude nor the unchanged four-cycle is a full symmetric completion with Y constantly9. -/
theorem witness_nines_cannot_reach_centre (S P Q Z Y A : Nat → Nat) (K a : Nat) (p : Fin 10)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 2 * a ≤ K + 1)
    (hCut : sameEarlierCut S P Q Z Y K a = witnessCut p) :
    ¬ (∀ r, a ≤ r → 2 * r < K + 1 → Y r = 9) := by
  obtain ⟨r, har, hr, hLarge, _hNext, _hExit⟩ :=
    witness_cut_forces_exit S P Q Z Y A K a p hRows hRoom hCut
  intro hNine
  have hn := hNine r har hr
  omega

/-- The original source3/4/10 prefix, every SixNineZeroPorts field and FirstHighCut are retained. Required room follows from the SAME first-high half bound. -/
theorem paired_source_endpoint (S v P Q Z Y A : Nat → Nat) (K m a : Nat) (p : Fin 10)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hPorts : SixNineZeroPorts S v K) (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (ha : a ≤ m)
    (hCut : sameEarlierCut S P Q Z Y K a = witnessCut p) :
    (Admissible K S ∧ carry S K = 0 ∧
      (∀ i, i < K → nextColumns S K i = P i) ∧
      SixNineZeroPorts S v K ∧ FourStepRows P Q Z Y A K ∧
      FirstHighCut P K 3 m) ∧
    S 0 = 3 ∧ S 1 = 4 ∧ S 2 = 10 ∧
    (∃ r, a ≤ r ∧ 2 * r < K + 1 ∧ 10 ≤ Y r ∧
      carry Y (r + 1) = 1 ∧
      (∀ q : Fin 10, sameEarlierCut S P Q Z Y K (r + 1) ≠ witnessCut q)) := by
  have hm := hFirst.half
  have hRoom : 2 * a ≤ K + 1 := by omega
  refine ⟨⟨hS, hSng, hSP, hPorts, hRows, hFirst⟩,
    hPorts.outer, hPorts.second, hPorts.third, ?_⟩
  exact witness_cut_forces_exit S P Q Z Y A K a p hRows hRoom hCut

#print axioms cycleCut
#print axioms witness_y_ports
#print axioms cycle_source_centre_iff
#print axioms cycle_q_centre_mismatch
#print axioms even_source_centre_phases
#print axioms even_cycle_centre_impossible
#print axioms odd_witness_centre_impossible
#print axioms odd_middle_not_nine
#print axioms reverse_low_step
#print axioms reverse_low_strip
#print axioms reverse_zero_one_forces_high
#print axioms witness_cut_forces_exit
#print axioms witness_nines_cannot_reach_centre
#print axioms paired_source_endpoint

end Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore
