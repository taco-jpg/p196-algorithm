import P196.Foundations.LychrelDigitSums

/-! SOURCE ONLY: not kernel checked in this execution. Conditional bridge for
ordered periodic stock flows. No concrete accepting cycle is supplied. -/
namespace P196.AffinePeriodicStock
open DecimalDigits FoldedDecimal
set_option autoImplicit false

def PrefixEq (L : Nat) (q r : Nat → Nat) : Prop :=
  ∀ i, i < L → q i = r i

theorem valid_congr (L : Nat) (q r : Nat → Nat)
    (hv : Admissible L q) (he : PrefixEq L q r) : Admissible L r := by
  refine ⟨hv.1, ?_, ?_, ?_, ?_⟩
  · rw [← he 0 hv.1]; exact hv.2.1
  · intro i hi; rw [← he i hi]; exact hv.2.2.1 i hi
  · intro i hi
    rw [← he i hi, ← he (L - 1 - i) (by omega)]
    exact hv.2.2.2.1 i hi
  · intro i hi hm; rw [← he i hi]; exact hv.2.2.2.2 i hi hm

theorem safe_congr (L : Nat) (q r : Nat → Nat) (hL : 0 < L)
    (he : PrefixEq L q r) (hs : ¬ BadWord L q) : ¬ BadWord L r := by
  intro hb
  apply hs
  rcases hb with hb | ⟨h0,hb⟩
  · exact Or.inl (fun i hi => by rw [he i hi]; exact hb i hi)
  · refine Or.inr ⟨?_, ?_⟩
    · rw [he 0 hL]; exact h0
    · intro i hi; rw [he i hi]; exact hb i hi

theorem width_congr (L : Nat) (q r : Nat → Nat)
    (he : PrefixEq L q r) : nextWidth q L = nextWidth r L := by
  unfold nextWidth
  rw [carry_congr_upto q r L he L (Nat.le_refl L)]

theorem columns_congr (L : Nat) (q r : Nat → Nat)
    (he : PrefixEq L q r) :
    PrefixEq (nextWidth q L) (nextColumns q L) (nextColumns r L) := by
  intro i hi
  have hc := carry_congr_upto q r L he L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · have hr : carry r L = 0 := hc.symm.trans hz
    have hw : nextWidth q L = L := by simp [nextWidth,hz]
    rw [hw] at hi
    simp only [nextColumns,hz,hr,if_true,columnSum,reflected]
    rw [output_congr_upto q r L he i hi,
      output_congr_upto q r L he (L - 1 - i) (by omega)]
  · have hr : carry r L ≠ 0 := by intro h; exact hz (hc.trans h)
    simp only [nextColumns,hz,hr,if_false,columnSum,reflected]
    rw [extended_congr_upto q r L he i,
      extended_congr_upto q r L he (L + 1 - 1 - i)]

/-- The admissible padding domain can be an upward cone with prescribed
multiples. Every intermediate width, finite prefix, and bad-word obligation
is explicit. A candidate physical macro must discharge all of them. -/
theorem coneRenewalExists {X : Type} (T : Nat) (x0 : X)
    (D : X → Prop) (W : Nat → X → Nat) (Q : Nat → X → Nat → Nat)
    (R : X → X) (hT : 0 < T) (hx0 : D x0)
    (hR : ∀ x, D x → D (R x))
    (hAd : ∀ t x, t < T → D x → Admissible (W t x) (Q t x))
    (hSafe : ∀ t x, t < T → D x → ¬ BadWord (W t x) (Q t x))
    (hStepW : ∀ t x, t < T → D x →
      nextWidth (Q t x) (W t x) = W (t+1) x)
    (hStepQ : ∀ t x, t < T → D x →
      PrefixEq (W (t+1) x) (nextColumns (Q t x) (W t x)) (Q (t+1) x))
    (hRetW : ∀ x, D x → W T x = W 0 (R x))
    (hRetQ : ∀ x, D x → PrefixEq (W T x) (Q T x) (Q 0 (R x))) :
    Lychrel196.DecimalLychrelExistence := by
  let A : Nat → (Nat → Nat) → Prop := fun L q =>
    ∃ t x, t < T ∧ D x ∧ L = W t x ∧ PrefixEq L q (Q t x)
  apply symbolic_language_implies_decimal_existence A
  · intro L q ha
    rcases ha with ⟨t,x,ht,hx,rfl,he⟩
    exact valid_congr _ _ _ (hAd t x ht hx) (fun i hi => (he i hi).symm)
  · exact ⟨W 0 x0,Q 0 x0,0,x0,hT,hx0,rfl,fun _ _ => rfl⟩
  · intro L q ha
    rcases ha with ⟨t,x,ht,hx,rfl,he⟩
    have hw := (width_congr (W t x) q (Q t x) he).trans (hStepW t x ht hx)
    have hq : PrefixEq (nextWidth q (W t x)) (nextColumns q (W t x)) (Q (t+1) x) := by
      intro i hi
      have hi' : i < W (t+1) x := by rwa [hw] at hi
      exact (columns_congr (W t x) q (Q t x) he i hi).trans (hStepQ t x ht hx i hi')
    by_cases hlast : t+1 = T
    · refine ⟨0,R x,hT,hR x hx,?_,?_⟩
      · rw [hw,hlast,hRetW x hx]
      · intro i hi
        have hmid := hq i hi
        rw [hlast] at hmid
        have hi' : i < W T x := by simpa only [hw,hlast] using hi
        exact hmid.trans (hRetQ x hx i hi')
    · exact ⟨t+1,x,by omega,hx,hw,hq⟩
  · intro L q ha
    rcases ha with ⟨t,x,ht,hx,rfl,he⟩
    exact safe_congr _ _ _ (hAd t x ht hx).1 (fun i hi => (he i hi).symm) (hSafe t x ht hx)

#print axioms coneRenewalExists
end P196.AffinePeriodicStock
