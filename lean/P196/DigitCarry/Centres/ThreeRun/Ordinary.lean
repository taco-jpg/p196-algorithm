import P196.DigitCarry.Centres.ThreeRun.WordEscape
import P196.DigitCarry.Centres.EvenProfiles.Budgets
import P196.Dynamics.ExteriorStreams.OrdinaryExteriorHistories.Numeric

/-! The complete three-run theorem for ordinary decimal integers and
their canonical complete digit-pair profiles. -/

namespace PaperThreeRun

open Lychrel196 DecimalDigits DecimalQuantitativeMass

def profileRuns (n : Nat) : Nat := runCount (Agent109.pairWord n)

theorem digits_length (n : Nat) : (Agent109.digits n).length=decimalLength n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      simp [Agent109.digits_zero,decimalLength_zero]
    · rw [Agent109.digits_pos n hn,List.length_cons,decimalLength]
      simp only [hn,↓reduceDIte]
      rw [ih (n/10) (Nat.div_lt_self (by omega) (by decide))]

theorem profile_length (n : Nat) : (Agent109.pairWord n).length=decimalLength n := by
  rw [Agent109.pairWord,Agent109.pair,Agent109.zipAdd_length _ _ (by simp),digits_length]

theorem profile_symmetric (n : Nat) : (Agent109.pairWord n).reverse=Agent109.pairWord n := by
  unfold Agent109.pairWord Agent109.pair
  rw [Agent109.zipAdd_reverse _ _ (by simp),List.reverse_reverse,Agent109.zipAdd_comm]

theorem profile_outer_positive (n a : Nat) (ha : (Agent109.pairWord n).head?=some a) : 0<a := by
  have hh := congrArg List.getLast? (profile_symmetric n)
  rw [List.getLast?_reverse] at hh
  exact Agent109.lastPos_pairWord n a (hh.symm.trans ha)

theorem profile_step (n : Nat) :
    Agent109.pairWord (step n)=Agent109.stepWord (Agent109.pairWord n) := by
  rw [Agent109.Compat.step_eq,Agent109.pairWord_step]

theorem palNext_iff (n : Nat) : PalNext (Agent109.pairWord n) ↔ Palindrome (step n) := by
  rw [Agent109.Compat.palindrome_eq,Agent109.palindrome_iff]
  rw [Agent5.OrdinaryExteriorHistories.digits_step_eq_normalize]
  rfl

/-- REPORT_207 (3), for the complete canonical column-sum word of an
ordinary decimal integer. Both additions use unpadded ordinary reversal. -/
theorem ordinary_two_step_escape (n : Nat) (hwidth : 5≤decimalLength n)
    (hc : profileRuns n≤3) :
    Palindrome (step n) ∨ Palindrome (step (step n)) ∨
      5≤profileRuns (step n) ∨ 5≤profileRuns (step (step n)) := by
  have hw := word_two_step_escape (Agent109.pairWord n) (profile_symmetric n)
    (Agent109.bounded_pair_digits n) (profile_outer_positive n)
    (by rw [profile_length]; exact hwidth) hc
  have hs := (profile_step n).symm
  rcases hw with hp | hp | hr | hr
  · exact Or.inl ((palNext_iff n).mp hp)
  · rw [hs] at hp
    exact Or.inr (Or.inl ((palNext_iff (step n)).mp hp))
  · exact Or.inr (Or.inr (Or.inl (by simpa [profileRuns,profile_step] using hr)))
  · exact Or.inr (Or.inr (Or.inr (by simpa [profileRuns,profile_step] using hr)))

theorem ordinary_three_window (n : Nat) (hwidth : 5≤decimalLength n)
    (hp1 : ¬ Palindrome (step n)) (hp2 : ¬ Palindrome (step (step n))) :
    5≤profileRuns n ∨ 5≤profileRuns (step n) ∨ 5≤profileRuns (step (step n)) := by
  by_cases hc : 5≤profileRuns n
  · exact Or.inl hc
  · have hne : Agent109.pairWord n≠[] := by
      intro he
      have hh := profile_length n
      rw [he,List.length_nil] at hh
      omega
    have hsmall := symmetric_small_count (Agent109.pairWord n) hne (profile_symmetric n)
      (by change profileRuns n≤4; omega)
    have h3 : profileRuns n≤3 := by unfold profileRuns; omega
    rcases ordinary_two_step_escape n hwidth h3 with hp | hp | hr | hr
    · exact False.elim (hp1 hp)
    · exact False.elim (hp2 hp)
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)

theorem orbit_width_mono (n : Nat) (hn : 0<n) (t : Nat) :
    decimalLength n≤decimalLength (orbit n t) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have hs := PaperEvenProfiles.decimal_length_step_mono (orbit n t) (orbit_positive n hn t)
    exact Nat.le_trans ih hs

theorem orbit_width_from (n : Nat) (hn : 0<n) (t₀ t : Nat) (ht : t₀≤t) :
    decimalLength (orbit n t₀)≤decimalLength (orbit n t) := by
  have hs := orbit_width_mono (orbit n t₀) (orbit_positive n hn t₀) (t-t₀)
  rw [← LychrelCertificates.orbit_add,show t₀+(t-t₀)=t by omega] at hs
  exact hs

theorem orbit_three_window (n : Nat) :
    (hn : 0<n) →
    (hp : IsLychrel n) →
    (t : Nat) →
    (hwidth : 5≤decimalLength (orbit n t)) →
    (∃ j, j<3 ∧ 5≤profileRuns (orbit n (t+j))) := fun _hn hp t hwidth => by
  have h1 : ¬ Palindrome (step (orbit n t)) := hp (t+1)
  have h2 : ¬ Palindrome (step (step (orbit n t))) := hp (t+2)
  rcases ordinary_three_window (orbit n t) hwidth h1 h2 with h | h | h
  · exact ⟨0,by omega,by simpa using h⟩
  · exact ⟨1,by omega,h⟩
  · exact ⟨2,by omega,h⟩

theorem reaches_width_five (n : Nat) (hn : 0<n) :
    ∃ t, 5≤decimalLength (orbit n t) := by
  obtain ⟨d,L,hcan⟩ := canonical_exists n hn
  have ha := NormalizationBridge.canonical_admissible n d L hcan
  obtain ⟨t,ht⟩ := DecimalUnboundedMass.iterPairs_width_unbounded (columnSum d L) L 4 ha
  obtain ⟨e,he,_⟩ := OverflowCarryNormalization.iterPairs_representation n d (columnSum d L) L t
    hcan (fun i hi => rfl)
  have hl := decimalLength_of_canonical _ _ _ he
  exact ⟨t,by omega⟩

theorem eventual_three_windows (n : Nat) (hn : 0<n) (hp : IsLychrel n) :
    ∃ t₀, ∀ t, t₀≤t → ∃ j, j<3 ∧ 5≤profileRuns (orbit n (t+j)) := by
  obtain ⟨t₀,ht₀⟩ := reaches_width_five n hn
  exact ⟨t₀,fun t ht => orbit_three_window n hn hp t
    (Nat.le_trans ht₀ (orbit_width_from n hn t₀ t ht))⟩

end PaperThreeRun
