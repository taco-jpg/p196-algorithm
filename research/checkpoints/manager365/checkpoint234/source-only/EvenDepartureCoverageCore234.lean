import P196.Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

/-!
The missing EVEN preceding-coefficient departure coverage.
The existing64-entry PrefixInvariant is consumed, not its closure reproved.
The finite projection has10240 bounded candidates. A selected local cut
is not asserted to be a realizable full word. SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

set_option autoImplicit false
set_option Elab.async false

/-- Full even-case cut coverage, with every reflected bit retained. -/
def SelectedEvenCut (s : PrefixCut) : Prop :=
  s = (⟨0, 0, 0, 0, 1, 0, 0, 1⟩ : PrefixCut) ∨
  s = (⟨0, 0, 0, 1, 1, 0, 0, 1⟩ : PrefixCut) ∨
  s = (⟨4, 0, 0, 0, 0, 0, 0, 1⟩ : PrefixCut) ∨
  s = (⟨4, 0, 0, 1, 0, 0, 0, 1⟩ : PrefixCut) ∨
  s = (⟨6, 0, 0, 0, 0, 1, 1, 1⟩ : PrefixCut) ∨
  s = (⟨6, 0, 0, 1, 0, 1, 1, 1⟩ : PrefixCut) ∨
  s = (⟨12, 0, 1, 0, 0, 0, 1, 1⟩ : PrefixCut) ∨
  s = (⟨12, 0, 1, 1, 0, 0, 1, 1⟩ : PrefixCut) ∨
  s = (⟨18, 0, 1, 0, 0, 1, 0, 1⟩ : PrefixCut) ∨
  s = (⟨18, 0, 1, 1, 0, 1, 0, 1⟩ : PrefixCut) ∨
  s = (⟨18, 0, 1, 0, 0, 1, 1, 0⟩ : PrefixCut) ∨
  s = (⟨18, 0, 1, 1, 0, 1, 1, 0⟩ : PrefixCut) ∨
  s = (⟨14, 0, 1, 0, 1, 1, 1, 0⟩ : PrefixCut) ∨
  s = (⟨14, 0, 1, 1, 1, 1, 1, 0⟩ : PrefixCut) ∨
  s = (⟨6, 0, 0, 0, 1, 1, 0, 0⟩ : PrefixCut) ∨
  s = (⟨6, 0, 0, 1, 1, 1, 0, 0⟩ : PrefixCut) ∨
  s = (⟨0, 0, 0, 0, 1, 0, 1, 0⟩ : PrefixCut) ∨
  s = (⟨0, 0, 0, 1, 1, 0, 1, 0⟩ : PrefixCut)

private local instance departureDecision :
    ∀ (s t : PrefixCut) (p q z y a : Nat), Decidable (DepartureEdge s t p q z y a) :=
  fun s t p q z y a => by
    unfold DepartureEdge PrefixBounded PrefixSafe
    infer_instance

private local instance selectedDecision : DecidablePred SelectedEvenCut :=
  fun s => by
    unfold SelectedEvenCut
    infer_instance

private theorem finite_even_departures
    (s : PrefixCut) (hI : PrefixInvariant s) :
    ∀ (p : Fin 10) (bp bq bz byp : Fin 2),
      let c := prefixCandidate s p.val bp.val bq.val bz.val byp.val
      s.previousQ % 2 = 0 →
      DepartureEdge s c.target p.val c.q c.z c.y (candidateA s c) →
      SelectedEvenCut s := by
  obtain ⟨i, rfl⟩ := hI
  revert i
  set_option maxRecDepth 20000 in
    decide +kernel

theorem even_departure_profiles
    (s t : PrefixCut) (p q z y a : Nat)
    (hI : PrefixInvariant s) (hEdge : DepartureEdge s t p q z y a)
    (hEven : s.previousQ % 2 = 0) :
    SelectedEvenCut s := by
  have hCopy := hEdge
  rcases hCopy with ⟨_hs, ht, hp, _hq, _hz, _hy, _hSafe, _hSafeNext,
    _hprev, _hpb, _hql, _hqb, _hzl, _hzb, _hyl, _hyb, _hpq,
    _hqz, _hzy, hya, _hLower, _hUpper⟩
  rcases ht with ⟨_htprev, hbp, _htql, hbq, _htzl, hbz, _htyl, hby⟩
  have hCandidate := departure_candidate_equations s t p q z y a hEdge
  have hA :
      candidateA s (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack) = a := by
    unfold candidateA
    rw [hCandidate.1, hCandidate.2.2.2]
    omega
  have hFinite := finite_even_departures s hI
    ⟨p, by omega⟩ ⟨t.pBack, by omega⟩
    ⟨t.qBack, by omega⟩ ⟨t.zBack, by omega⟩ ⟨t.yBack, by omega⟩
  dsimp only at hFinite
  rw [hA, hCandidate.1, hCandidate.2.1, hCandidate.2.2.1,
    hCandidate.2.2.2] at hFinite
  exact hFinite hEven hEdge

/-- Physical coverage of the even-predecessor bad-order subcase.
There is no new bound on m-j in this theorem. -/
theorem bad_order_even_departure_profiles
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8)
    (hEven : Q (j - 1) % 2 = 0) :
    SelectedEvenCut (samePrefixCut P Q Z Y K j) := by
  have hE := same_departure_edge P Q Z Y A K j hR
    (by omega) (by have hValid := hFirst.valid; omega)
    (hFirst.low_carries j (by omega))
    (hFirst.low_carries (j + 1) (by omega))
    (hFirst.before j hBad) hLower hUpper
  exact even_departure_profiles
    (samePrefixCut P Q Z Y K j) (samePrefixCut P Q Z Y K (j + 1))
    (P j) (Q j) (Z j) (Y j) (A j) hInvariant hE hEven

/-- Coverage of both parities for every SAME bad-order departure.
The two odd profiles and eighteen even profiles remain alternatives,
not accepted full-word witnesses or a resolution of the original orbit. -/
theorem bad_order_departure_coverage
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8) :
    SelectedOddCut (samePrefixCut P Q Z Y K j) ∨
    SelectedEvenCut (samePrefixCut P Q Z Y K j) := by
  by_cases hEven : Q (j - 1) % 2 = 0
  · exact Or.inr (bad_order_even_departure_profiles
      P Q Z Y A K m j hR hFirst hInvariant hj hBad hLower hUpper hEven)
  · have hOdd : Q (j - 1) % 2 = 1 := by
      have hMod := Nat.mod_lt (Q (j - 1)) (by omega : 0 < 2)
      omega
    exact Or.inl (bad_order_odd_departure_profiles
      P Q Z Y A K m j hR hFirst hInvariant hj hBad hLower hUpper hOdd)

#print axioms SelectedEvenCut
#print axioms even_departure_profiles
#print axioms bad_order_even_departure_profiles
#print axioms bad_order_departure_coverage

end Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore
