import P196.RepunitQuotients.PeriodicCarryForcingPhysical

/-! Finite-prefix version: no hypotheses on columns beyond the
    specified fixed cut. A true developing center may lie arbitrarily
    farther inward. This still requires genuine original transitions
    at every retained column and a periodic full carry waveform. -/
namespace Fusion196.PeriodicCarryForcingPrefix
open Fusion196.PeriodicCarryForcing
open Fusion196.PeriodicCarryForcingPhysical
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true

theorem triangular_difference_zero_prefix
    (D : Nat → Nat → Int) (g : Nat → Bool) (B K : Nat)
    (hb : ∀ t i, i<K → -(B : Int) ≤ D t i ∧ D t i ≤ (B : Int))
    (hf : ∀ t, ∃ u : Nat, t ≤ u ∧ g u = false)
    (hs : ∀ t i, i<K → D (t+1) i =
      if g t then D t i + (if i = 0 then 0 else D t (i-1))
      else 2 * D t i) :
    ∀ i, i<K → ∀ t, D t i = 0 := by
  intro i
  induction i with
  | zero =>
    intro hi
    apply bounded_doubling_zero (fun t => D t 0) B
    · intro t
      have h := hs t 0 hi
      cases hg : g t
      · right; simpa [hg] using h
      · left; simpa [hg] using h
    · intro t
      obtain ⟨u, htu, hgu⟩ := hf t
      exact ⟨u, htu, by simpa [hgu] using hs u 0 hi⟩
    · exact fun t => hb t 0 hi
  | succ i ih =>
    intro hi
    have hi' : i<K := by omega
    have hz := ih hi'
    apply bounded_doubling_zero (fun t => D t (i+1)) B
    · intro t
      have h := hs t (i+1) hi
      cases hg : g t
      · right; simpa [hg] using h
      · left; simpa [hg,hz t] using h
    · intro t
      obtain ⟨u,htu,hgu⟩ := hf t
      exact ⟨u,htu,by simpa [hgu] using hs u (i+1) hi⟩
    · exact fun t => hb t (i+1) hi

theorem periodic_coefficients_prefix
    (q b : Nat → Nat → Int) (g : Nat → Bool) (P B K : Nat)
    (hq : ∀ t i, i<K → 0 ≤ q t i ∧ q t i ≤ (B : Int))
    (hg : ∀ t, g (t+P) = g t)
    (hc : ∀ t i, i<K → b (t+P) i = b t i)
    (hf : ∀ t, ∃ u : Nat, t ≤ u ∧ g u = false)
    (hs : ∀ t i, i<K → q (t+1) i =
      (if g t then q t i + (if i = 0 then 0 else q t (i-1))
        else 2 * q t i) + b t i) :
    ∀ t i, i<K → q (t+P) i = q t i := by
  let D := fun t i => q (t+P) i - q t i
  have hb : ∀ t i, i<K → -(B : Int) ≤ D t i ∧ D t i ≤ (B : Int) := by
    intro t i hi
    have h1 := hq (t+P) i hi
    have h0 := hq t i hi
    dsimp [D]
    omega
  have hd : ∀ t i, i<K → D (t+1) i =
      if g t then D t i + (if i=0 then 0 else D t (i-1))
      else 2 * D t i := by
    intro t i hi
    have h1 := hs (t+P) i hi
    have h0 := hs t i hi
    rw [hg t,hc t i hi] at h1
    have ht : t+1+P = t+P+1 := by omega
    dsimp [D]
    rw [ht]
    cases hgt : g t
    · simp [hgt] at h1 h0 ⊢
      omega
    · by_cases h0i : i=0
      · subst i
        simp [hgt] at h1 h0 ⊢
        omega
      · simp [hgt,h0i] at h1 h0 ⊢
        omega
  intro t i hi
  have hz := triangular_difference_zero_prefix D g B K hb hf hd i hi t
  dsimp [D] at hz
  omega

theorem physical_prefix_same_period
    (q : Nat → Nat → Nat) (p : Nat → Nat → State) (g : Nat → Bool) (P K : Nat)
    (htr : ∀ t i, i<K → Transition (p t i) (q t i) (p t (i+1)))
    (hout : ∀ t i, i<K → q (t+1) i = emit (p t i) (q t i) (p t (i+1)).high)
    (hhead : ∀ t, p t 0 = initial (if g t then 1 else 0))
    (hov : ∀ t i, i<K → (p t i).overflow = if g t then 1 else 0)
    (hg : ∀ t, g (t+P) = g t)
    (hl : ∀ t i, i≤K → (p (t+P) i).low = (p t i).low)
    (hh : ∀ t i, i≤K → (p (t+P) i).high = (p t i).high)
    (hf : ∀ t, ∃ u : Nat, t ≤ u ∧ g u = false) :
    ∀ t i, i<K → q (t+P) i = q t i := by
  have hbound : ∀ t i, i<K → 0 ≤ Int.ofNat (q t i) ∧ Int.ofNat (q t i) ≤ 18 := by
    intro t i hi
    have hb := (htr t i hi).1
    simp only [Int.ofNat_eq_coe]
    omega
  have hfp : ∀ t i, i<K → forcing p g (t+P) i = forcing p g t i := by
    intro t i hi
    have h0 : i≤K := by omega
    have h1 : i+1≤K := by omega
    have hm : i-1≤K := by omega
    unfold forcing
    rw [hg t]
    simp only [hl t i h0,hl t (i+1) h1,hh t i h0,hh t (i+1) h1,hh t (i-1) hm]
  have hstep : ∀ t i, i<K → Int.ofNat (q (t+1) i) =
      (if g t then Int.ofNat (q t i) +
        (if i=0 then 0 else Int.ofNat (q t (i-1)))
        else 2 * Int.ofNat (q t i)) + forcing p g t i := by
    intro t i hi
    rw [hout t i hi]
    cases hgt : g t
    · have ho := hov t i hi
      simp [hgt] at ho
      have h := flat_emit_int _ _ _ (htr t i hi) ho
      simp [forcing,hgt]
      simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
      omega
    · by_cases h0i : i=0
      · subst i
        have h0 := hhead t
        simp [hgt] at h0
        have h := grow_emit_head_int _ _ _ (htr t 0 hi) h0
        simp [forcing,hgt]
        simp only [Nat.zero_add,Int.ofNat_eq_coe,Int.natCast_add] at *
        omega
      · have he : i-1+1=i := by omega
        have hm : i-1<K := by omega
        have hp := htr t (i-1) hm
        rw [he] at hp
        have ho := hov t i hi
        have ho' := hov t (i-1) hm
        simp [hgt] at ho ho'
        have hg0 : (p t i).overflow ≠ 0 := by omega
        have hg1 : (p t (i-1)).overflow ≠ 0 := by omega
        have h := grow_emit_inner_int _ _ _ _ _ hp (htr t i hi) hg1 hg0
        simp [forcing,hgt,h0i]
        simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
        omega
  intro t i hi
  have hz := periodic_coefficients_prefix
    (fun t i => Int.ofNat (q t i)) (forcing p g) g P 18 K hbound hg hfp hf hstep t i hi
  simp only [Int.ofNat_eq_coe] at hz
  omega

#print axioms Fusion196.PeriodicCarryForcingPrefix.triangular_difference_zero_prefix
#print axioms Fusion196.PeriodicCarryForcingPrefix.periodic_coefficients_prefix
#print axioms Fusion196.PeriodicCarryForcingPrefix.physical_prefix_same_period
end Fusion196.PeriodicCarryForcingPrefix
