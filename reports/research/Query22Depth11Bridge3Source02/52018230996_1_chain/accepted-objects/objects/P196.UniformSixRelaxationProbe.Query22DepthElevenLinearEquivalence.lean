import P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction

/-!
Equivalent quotient-band and linear-update formulation of the SAME
depth-eleven pointwise laws. Only 35 depth-one first quotients and
18 even-row depth-eleven second quotients are auxiliary coordinates.
The original arrays and observations are preserved. No terminal low/high
port, hidden temporal equality, C0 restriction or solver outcome is used.
-/
namespace UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

open Query22DepthElevenFiniteBridge

/-- Decimal quotient band, with no division or remainder in its body. -/
def DecimalBand (x q : Nat) : Prop :=
  10*q ≤ x ∧ x ≤ 10*q+9

theorem quotient_band_iff (x q : Nat) :
    x/10=q ↔ DecimalBand x q := by
  unfold DecimalBand
  omega

theorem residue_sum_linear_iff (x y out q r : Nat)
    (hx : x/10=q) (hy : y/10=r) :
    out=x%10+y%10 ↔ out+10*(q+r)=x+y := by
  have hxd : x=10*q+x%10 := by omega
  have hyd : y=10*r+y%10 := by omega
  omega

def firstQuotient (l : Nat → Nat → Nat) (K : Nat → Nat)
    (i d : Nat) : Nat :=
  if d=1 then K i else l i (d-1)

def evenSecondQuotient (h : Nat → Nat → Nat) (J : Nat → Nat)
    (i d : Nat) : Nat :=
  if d=11 then J i else h i (d+1)

def canonicalK (a l : Nat → Nat → Nat) (i : Nat) : Nat :=
  (a i 1+l i 1)/10

def canonicalJ (a h : Nat → Nat → Nat) (i : Nat) : Nat :=
  (a i 12+h i 11)/10

/--
Exactly the original source bounds, quotient bands and linear balances.
K is constrained only at source rows0..34. J is constrained only at even
source rows0..34, namely0,2,...,34. Unused function arguments impose no law.
-/
structure LinearPointwise (a l h : Nat → Nat → Nat)
    (K J : Nat → Nat) : Prop where
  bounds : ∀ i, i≤34 → ∀ d, a i d≤18 ∧ l i d≤1 ∧ h i d≤1
  low : ∀ i, i≤34 → ∀ d, 1≤d → d≤10 →
    DecimalBand (a i (d+1)+l i (d+1)) (l i d)
  high : ∀ i, i≤34 → ∀ d, 1≤d → d≤11 →
    DecimalBand (a i d+h i (d-1)) (h i d)
  initial : ∀ i, i≤34 →
    K i≤1 ∧ DecimalBand (a i 1+l i 1) (K i)
  outer_even : ∀ i, i≤34 → i%2=0 →
    J i≤1 ∧ DecimalBand (a i 12+h i 11) (J i)
  even : ∀ i, i≤34 → i%2=0 → ∀ d, 1≤d → d≤11 →
    a (i+1) d+10*(firstQuotient l K i d+evenSecondQuotient h J i d)=
      (a i d+l i d)+(a i (d+1)+h i d)
  odd : ∀ i, i<34 → i%2=1 → ∀ d, 1≤d → d≤11 →
    a (i+1) d+10*(firstQuotient l K i d+h i d)=
      (a i d+l i d)+(a i d+h i (d-1))

private theorem first_quotient_of_low
    (a l : Nat → Nat → Nat) (K : Nat → Nat) (i d : Nat)
    (hp : 1≤d) (hu : d≤11)
    (hk : (a i 1+l i 1)/10=K i)
    (low : ∀ e, 1≤e → e≤10 →
      l i e=(a i (e+1)+l i (e+1))/10) :
    (a i d+l i d)/10=firstQuotient l K i d := by
  by_cases hd : d=1
  · subst d
    simpa only [firstQuotient, if_pos rfl] using hk
  · have hlo : 1≤d-1 := by omega
    have hhi : d-1≤10 := by omega
    have hs : d-1+1=d := by omega
    have he := low (d-1) hlo hhi
    simpa only [firstQuotient, if_neg hd, hs] using he.symm

private theorem even_quotient_of_high
    (a h : Nat → Nat → Nat) (J : Nat → Nat) (i d : Nat)
    (_hp : 1≤d) (hu : d≤11)
    (hj : (a i 12+h i 11)/10=J i)
    (high : ∀ e, 1≤e → e≤11 →
      h i e=(a i e+h i (e-1))/10) :
    (a i (d+1)+h i d)/10=evenSecondQuotient h J i d := by
  by_cases hd : d=11
  · subst d
    simpa only [evenSecondQuotient, if_pos rfl] using hj
  · have hlo : 1≤d+1 := by omega
    have hhi : d+1≤11 := by omega
    have hs : d+1-1=d := by omega
    have he := high (d+1) hlo hhi
    simpa only [evenSecondQuotient, if_neg hd, hs] using he.symm

theorem linear_of_pointwise {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 34 11) :
    LinearPointwise a l h (canonicalK a l) (canonicalJ a h) := by
  refine ⟨r.bounds, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi d hp hu
    exact (quotient_band_iff _ _).mp (r.low i hi d hp (by omega)).symm
  · intro i hi d hp hu
    exact (quotient_band_iff _ _).mp (r.high i hi d hp hu).symm
  · intro i hi
    have ha : a i 1≤18 := (r.bounds i hi 1).1
    have hl : l i 1≤1 := (r.bounds i hi 1).2.1
    refine ⟨?_, (quotient_band_iff _ _).mp rfl⟩
    change (a i 1+l i 1)/10≤1
    omega
  · intro i hi _heven
    have ha : a i 12≤18 := (r.bounds i hi 12).1
    have hh : h i 11≤1 := (r.bounds i hi 11).2.2
    refine ⟨?_, (quotient_band_iff _ _).mp rfl⟩
    change (a i 12+h i 11)/10≤1
    omega
  · intro i hi heven d hp hu
    have hf := first_quotient_of_low a l (canonicalK a l) i d hp hu rfl
      (fun e he hmax => r.low i hi e he (by omega))
    have hs := even_quotient_of_high a h (canonicalJ a h) i d hp hu rfl
      (fun e he hmax => r.high i hi e he hmax)
    exact (residue_sum_linear_iff
      (a i d+l i d) (a i (d+1)+h i d) (a (i+1) d)
      (firstQuotient l (canonicalK a l) i d)
      (evenSecondQuotient h (canonicalJ a h) i d) hf hs).mp
      (r.even i hi heven d hp hu)
  · intro i hi hodd d hp hu
    have hi' : i≤34 := by omega
    have hf := first_quotient_of_low a l (canonicalK a l) i d hp hu rfl
      (fun e he hmax => r.low i hi' e he (by omega))
    have hs : (a i d+h i (d-1))/10=h i d :=
      (r.high i hi' d hp hu).symm
    exact (residue_sum_linear_iff
      (a i d+l i d) (a i d+h i (d-1)) (a (i+1) d)
      (firstQuotient l (canonicalK a l) i d) (h i d) hf hs).mp
      (r.odd i hi hodd d hp hu)

theorem pointwise_of_linear {a l h : Nat → Nat → Nat}
    {K J : Nat → Nat} (r : LinearPointwise a l h K J) :
    Pointwise a l h 34 11 := by
  have low : ∀ i, i≤34 → ∀ d, 1≤d → d≤10 →
      l i d=(a i (d+1)+l i (d+1))/10 := by
    intro i hi d hp hu
    exact ((quotient_band_iff _ _).mpr (r.low i hi d hp hu)).symm
  have high : ∀ i, i≤34 → ∀ d, 1≤d → d≤11 →
      h i d=(a i d+h i (d-1))/10 := by
    intro i hi d hp hu
    exact ((quotient_band_iff _ _).mpr (r.high i hi d hp hu)).symm
  refine ⟨r.bounds, ?_, high, ?_, ?_⟩
  · intro i hi d hp hu
    exact low i hi d hp (by omega)
  · intro i hi heven d hp hu
    have hk : (a i 1+l i 1)/10=K i :=
      (quotient_band_iff _ _).mpr (r.initial i hi).2
    have hj : (a i 12+h i 11)/10=J i :=
      (quotient_band_iff _ _).mpr (r.outer_even i hi heven).2
    have hf := first_quotient_of_low a l K i d hp hu hk
      (fun e he hmax => low i hi e he hmax)
    have hs := even_quotient_of_high a h J i d hp hu hj
      (fun e he hmax => high i hi e he hmax)
    exact (residue_sum_linear_iff
      (a i d+l i d) (a i (d+1)+h i d) (a (i+1) d)
      (firstQuotient l K i d) (evenSecondQuotient h J i d) hf hs).mpr
      (r.even i hi heven d hp hu)
  · intro i hi hodd d hp hu
    have hi' : i≤34 := by omega
    have hk : (a i 1+l i 1)/10=K i :=
      (quotient_band_iff _ _).mpr (r.initial i hi').2
    have hf := first_quotient_of_low a l K i d hp hu hk
      (fun e he hmax => low i hi' e he hmax)
    have hs : (a i d+h i (d-1))/10=h i d :=
      (high i hi' d hp hu).symm
    exact (residue_sum_linear_iff
      (a i d+l i d) (a i d+h i (d-1)) (a (i+1) d)
      (firstQuotient l K i d) (h i d) hf hs).mpr
      (r.odd i hi hodd d hp hu)

theorem pointwise_iff_exists_linear (a l h : Nat → Nat → Nat) :
    Pointwise a l h 34 11 ↔ ∃ K J : Nat → Nat, LinearPointwise a l h K J := by
  constructor
  · intro r
    exact ⟨canonicalK a l, canonicalJ a h, linear_of_pointwise r⟩
  · rintro ⟨K, J, r⟩
    exact pointwise_of_linear r

private theorem pointwise_depth_ten {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 34 11) : Pointwise a l h 34 10 := by
  refine ⟨r.bounds, ?_, ?_, ?_, ?_⟩
  · intro i hi d hp hu
    exact r.low i hi d hp (by omega)
  · intro i hi d hp hu
    exact r.high i hi d hp (by omega)
  · intro i hi he d hp hu
    exact r.even i hi he d hp (by omega)
  · intro i hi ho d hp hu
    exact r.odd i hi ho d hp (by omega)

/-- Equivalence preserves these same arrays and the unchanged observations. -/
theorem observed_rules_iff_exists_linear (a l h : Nat → Nat → Nat) :
    (Query22ThirdObservedLapTenthRules.Rules a l h ∧
      Query22ShiftedTenthBoundary.Boundary a l h ∧
      Query22ThirdObservedLapTenthRules.Values a ∧
      Query22ThirdObservedLapTenthRules.Inlets l) ↔
    ∃ K J : Nat → Nat, LinearPointwise a l h K J ∧
      Query22ThirdObservedLapTenthRules.Values a ∧
      Query22ThirdObservedLapTenthRules.Inlets l := by
  constructor
  · rintro ⟨hr, hb, hv, hl⟩
    have p := Query22DepthElevenFiniteRestriction.pointwise_of_rules_and_boundary hr hb
    exact ⟨canonicalK a l, canonicalJ a h, linear_of_pointwise p, hv, hl⟩
  · rintro ⟨K, J, r, hv, hl⟩
    have p := pointwise_of_linear r
    exact ⟨pointwise_tenth_rules (pointwise_depth_ten p),
      pointwise_eleventh_boundary p, hv, hl⟩

/--
No new decision result: this only composes the two preserved finite-bridge
directions with the same-array linear equivalence.
-/
theorem observed_linear_iff_finite_checks :
    (∃ a l h : Nat → Nat → Nat,
      ∃ K J : Nat → Nat, LinearPointwise a l h K J ∧
        Query22ThirdObservedLapTenthRules.Values a ∧
        Query22ThirdObservedLapTenthRules.Inlets l) ↔
    ∃ x : Assignment, Checks x := by
  constructor
  · rintro ⟨a, l, h, K, J, r, hv, hl⟩
    have observed := (observed_rules_iff_exists_linear a l h).mpr ⟨K, J, r, hv, hl⟩
    exact Query22DepthElevenFiniteRestriction.observed_rules_iff_finite.mp
      ⟨a, l, h, observed⟩
  · intro hc
    rcases Query22DepthElevenFiniteRestriction.observed_rules_iff_finite.mpr hc with
      ⟨a, l, h, hr, hb, hv, hl⟩
    rcases (observed_rules_iff_exists_linear a l h).mp ⟨hr, hb, hv, hl⟩ with
      ⟨K, J, r, hv', hl'⟩
    exact ⟨a, l, h, K, J, r, hv', hl'⟩

end UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence

#print axioms UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence.quotient_band_iff
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence.residue_sum_linear_iff
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence.linear_of_pointwise
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence.pointwise_of_linear
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence.pointwise_iff_exists_linear
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence.observed_rules_iff_exists_linear
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence.observed_linear_iff_finite_checks
