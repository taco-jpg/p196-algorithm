import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual

/-! SOURCE_ONLY_UNCOMPILED.
New fourth/fifth-column necessary constraints in the U2=15 arm. The actual
first-hit caller supplies every canonical row, width and future guard.
All earlier alternatives remain in EarlierHistory. No selected seed,
old classification replay, reachability converse or P196 exclusion is asserted.
The imported old R64 suppliers retain their native-timeout qualification. -/
namespace Direct196Nongrowth.K3NotNineFifteenFourthProfiles

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Correlated fourth-column alternatives. The variables h,k,j are the
SAME reflected carries of u,T,R at L-4; l is the next lower carry of T. -/
def FourthCases (x y z w l h k j : Nat) : Prop :=
  (x = 9 ∧ l = 0 ∧ h = 1 ∧ y = 0 ∧
    z = 1 + k ∧ w = 2 + 2 * k + j) ∨
  (x = 10 ∧ l = 0 ∧ y = 1 + h ∧
    z = 3 + 2 * h + k ∧ w = 6 + 4 * h + 2 * k + j) ∨
  (x = 11 ∧ l = 0 ∧ y = 3 + h ∧
    z = 7 + 2 * h + k ∧ w = 14 + 4 * h + 2 * k + j ∧
    (h = 1 → k = 0 ∧ j = 0)) ∨
  (x = 14 ∧ l = 1 ∧ y = 9 ∧ z = 9 ∧ w = 18 ∧
    h = 0 ∧ k = 0 ∧ j = 0)

/-- One complete physical prefix, with the next-column implication kept
conditional. This statement does not select the value11. -/
def FifteenContinuation (u : Nat → Nat) (L : Nat) : Prop :=
  carry u 4 = 1 ∧ carry (R u L) 4 = 0 ∧
  FourthCases (u 3) (T u L 3) (R u L 3) (Q u L 3)
    (carry (T u L) 4) (carry u (L - 4))
    (carry (T u L) (L - 4)) (carry (R u L) (L - 4)) ∧
  (u 3 = 14 →
    u 4 ≤ 1 ∨
    ((u 4 = 4 ∨ u 4 = 9) ∧ T u L 4 = 9 ∧ R u L 4 = 9 ∧ Q u L 4 = 18 ∧
      carry u (L - 5) = 0 ∧ carry (T u L) (L - 5) = 0 ∧
      carry (R u L) (L - 5) = 0))

private theorem fourth_scalar (x y z w l h k j : Nat)
    (hx : x ≤ 18) (hh : h ≤ 1) (hk : k ≤ 1) (hj : j ≤ 1)
    (hX : (x + h) / 10 = 1)
    (hY : (y + k) / 10 = 0)
    (hZ : (z + j) / 10 = 0)
    (eY : y = (x + 1) % 10 + (x + h) % 10)
    (eZ : z = (y + 1) % 10 + (y + k) % 10)
    (eW : w = z % 10 + (z + j) % 10)
    (eL : l = (y + 1) / 10) :
    FourthCases x y z w l h k j := by
  have hxLo : 9 ≤ x := by omega
  have hyHi : y ≤ 9 := by omega
  have hzHi : z ≤ 9 := by omega
  have hXY : y + 19 = 2 * x + h := by omega
  have hZW : w = 2 * z + j := by omega
  by_cases hyNine : y = 9
  · have hxFourteen : x = 14 := by omega
    have hH : h = 0 := by omega
    have hK : k = 0 := by omega
    have hZnine : z = 9 := by omega
    have hJ : j = 0 := by omega
    exact Or.inr (Or.inr (Or.inr
      ⟨hxFourteen, by omega, hyNine, hZnine, by omega, hH, hK, hJ⟩))
  · have hySmall : y ≤ 8 := by omega
    have hYZ : z = 2 * y + 1 + k := by omega
    have hyFour : y ≤ 4 := by omega
    have hChoices : x = 9 ∨ x = 10 ∨ x = 11 := by omega
    rcases hChoices with hNine | hTen | hEleven
    · exact Or.inl ⟨hNine, by omega, by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inl
        ⟨hTen, by omega, by omega, by omega, by omega⟩)
    · refine Or.inr (Or.inr (Or.inl
        ⟨hEleven, by omega, by omega, by omega, by omega, ?_⟩))
      intro hOne
      exact ⟨by omega, by omega⟩

private theorem fifth_scalar (x y z w h k j : Nat)
    (hh : h ≤ 1) (hk : k ≤ 1) (hj : j ≤ 1)
    (hX : (x + h) / 10 = 0)
    (hY : (y + k) / 10 = 0)
    (hZ : (z + j) / 10 = 0)
    (eY : y = (x + 1) % 10 + (x + h) % 10)
    (eZ : z = (y + 1) % 10 + (y + k) % 10)
    (eW : w = z % 10 + (z + j) % 10) :
    x ≤ 1 ∨
    ((x = 4 ∨ x = 9) ∧ y = 9 ∧ z = 9 ∧ w = 18 ∧ h = 0 ∧ k = 0 ∧ j = 0) := by
  have hxHi : x ≤ 9 := by omega
  have hyHi : y ≤ 9 := by omega
  have hzHi : z ≤ 9 := by omega
  have hZW : w = 2 * z + j := by omega
  by_cases hxNine : x = 9
  · right
    have hH : h = 0 := by omega
    have hYnine : y = 9 := by omega
    have hK : k = 0 := by omega
    have hZnine : z = 9 := by omega
    exact ⟨Or.inr hxNine, hYnine, hZnine, by omega, hH, hK, by omega⟩
  · have hxSmall : x ≤ 8 := by omega
    have hXY : y = 2 * x + 1 + h := by omega
    by_cases hyNine : y = 9
    · right
      have hK : k = 0 := by omega
      have hZnine : z = 9 := by omega
      exact ⟨Or.inl (by omega), hyNine, hZnine, by omega,
        by omega, hK, by omega⟩
    · have hySmall : y ≤ 8 := by omega
      have hYZ : z = 2 * y + 1 + k := by omega
      exact Or.inl (by omega)

private theorem adjacent_eighteens_grow
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5 ≤ L)
    (hGrow : carry q L = 1) (hThree : q 3 = 18) (hFour : q 4 = 18) :
    nextColumns q L 4 = 18 := by
  have hLow3 := carry_bounded q L hq.2.2.1 3 (by omega)
  have hLow4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    omega
  have hLow5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    omega
  have hAfter := carry_bounded q L hq.2.2.1 (L - 5) (by omega)
  have hTransition4 :=
    (folded_carry_transition q L 4 (by omega) hq.2.2.2.1).2
  have hIndex4 : L - 1 - 4 = L - 5 := by omega
  rw [hIndex4] at hTransition4
  have hBack4 : carry q (L - 4) = 1 := by omega
  have hTransition3 :=
    (folded_carry_transition q L 3 (by omega) hq.2.2.2.1).2
  have hIndex3 : L - 1 - 3 = L - 4 := by omega
  rw [hIndex3] at hTransition3
  have hBack3 : carry q (L - 3) = 1 := by omega
  have hBalance := next_column_overflow_interior q L 4 (by decide)
    (by omega) hq.2.2.2.1 hGrow
  have hIndex : L - 4 + 1 = L - 3 := by omega
  rw [hIndex] at hBalance
  change nextColumns q L 4 + 10 * (carry q 5 + carry q (L - 3)) =
    q 4 + q 3 + carry q 4 + carry q (L - 4) at hBalance
  omega

theorem fifteen_fourth_fifth_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hQ0 : Q u L 0 = 11)
    (hPrefix : ThreeZeroPrefix u L) (hFifteen : u 2 = 15) :
    FifteenContinuation u L := by
  have hT : Admissible L (T u L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  obtain ⟨_, _, _, hUl1, hTl1, hRl1, _, _, _⟩ :=
    outer_chain u L hu (by omega) hcU hcT hcR hQ0
  rcases hPrefix with ⟨hU0, hU1, hT1, hR1, _, _, _, hEither⟩
  have hSelected :
      u 2 = 15 ∧ T u L 2 = 11 ∧ R u L 2 = 3 ∧ Q u L 2 = 7 ∧
      carry u (L - 3) = 1 ∧ carry (T u L) (L - 3) = 0 ∧
      carry (R u L) (L - 3) = 0 := by
    rcases hEither with hA | hB
    · exact hA
    · have hSixteen := hB.1
      omega
  rcases hSelected with ⟨_, hT2, hR2, _, hUb3, hTb3, hRb3⟩
  have hUl2 : carry u 2 = 0 := by
    change (u 1 + carry u 1) / 10 = 0
    omega
  have hTl2 : carry (T u L) 2 = 1 := by
    change (T u L 1 + carry (T u L) 1) / 10 = 1
    omega
  have hRl2 : carry (R u L) 2 = 1 := by
    change (R u L 1 + carry (R u L) 1) / 10 = 1
    omega
  have hUl3 : carry u 3 = 1 := by
    change (u 2 + carry u 2) / 10 = 1
    omega
  have hTl3 : carry (T u L) 3 = 1 := by
    change (T u L 2 + carry (T u L) 2) / 10 = 1
    omega
  have hRl3 : carry (R u L) 3 = 0 := by
    change (R u L 2 + carry (R u L) 2) / 10 = 0
    omega
  have hi3 : 3 < L := by omega
  have hidx3 : L - 1 - 3 = L - 4 := by omega
  have hUt := (folded_carry_transition u L 3 hi3 hu.2.2.2.1).2
  have hTt := (folded_carry_transition (T u L) L 3 hi3 hT.2.2.2.1).2
  have hRt := (folded_carry_transition (R u L) L 3 hi3 hR.2.2.2.1).2
  rw [hidx3, hUb3] at hUt
  rw [hidx3, hTb3] at hTt
  rw [hidx3, hRb3] at hRt
  have hUe := folded_emission_no_overflow u L 3 hi3 hu.2.2.2.1 hcU
  have hTe := folded_emission_no_overflow (T u L) L 3 hi3 hT.2.2.2.1 hcT
  have hRe := folded_emission_no_overflow (R u L) L 3 hi3 hR.2.2.2.1 hcR
  simp only [hidx3, hUl3] at hUe
  simp only [hidx3, hTl3] at hTe
  simp only [hidx3, hRl3, Nat.add_zero] at hRe
  have hTl4 : carry (T u L) 4 = (T u L 3 + 1) / 10 := by
    change (T u L 3 + carry (T u L) 3) / 10 = _
    rw [hTl3]
  have hFour := fourth_scalar (u 3) (T u L 3) (R u L 3) (Q u L 3)
    (carry (T u L) 4) (carry u (L - 4))
    (carry (T u L) (L - 4)) (carry (R u L) (L - 4))
    (hu.2.2.1 3 hi3)
    (carry_bounded u L hu.2.2.1 (L - 4) (by omega))
    (carry_bounded (T u L) L hT.2.2.1 (L - 4) (by omega))
    (carry_bounded (R u L) L hR.2.2.1 (L - 4) (by omega))
    hUt.symm hTt.symm hRt.symm hUe hTe hRe hTl4
  have hUl4 : carry u 4 = 1 := by
    change (u 3 + carry u 3) / 10 = 1
    have hb := hu.2.2.1 3 hi3
    have hh := carry_bounded u L hu.2.2.1 (L - 4) (by omega)
    omega
  have hRl4 : carry (R u L) 4 = 0 := by
    change (R u L 3 + carry (R u L) 3) / 10 = 0
    omega
  refine ⟨hUl4, hRl4, hFour, ?_⟩
  intro hFourteen
  have hPorts : carry (T u L) 4 = 1 ∧ carry u (L - 4) = 0 ∧
      carry (T u L) (L - 4) = 0 ∧ carry (R u L) (L - 4) = 0 := by
    rcases hFour with hA | hB | hC | hD
    · have hx := hA.1
      omega
    · have hx := hB.1
      omega
    · have hx := hC.1
      omega
    · exact ⟨hD.2.1, hD.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2⟩
  have hi4 : 4 < L := by omega
  have hidx4 : L - 1 - 4 = L - 5 := by omega
  have hUtn := (folded_carry_transition u L 4 hi4 hu.2.2.2.1).2
  have hTtn := (folded_carry_transition (T u L) L 4 hi4 hT.2.2.2.1).2
  have hRtn := (folded_carry_transition (R u L) L 4 hi4 hR.2.2.2.1).2
  rw [hidx4, hPorts.2.1] at hUtn
  rw [hidx4, hPorts.2.2.1] at hTtn
  rw [hidx4, hPorts.2.2.2] at hRtn
  have hUen := folded_emission_no_overflow u L 4 hi4 hu.2.2.2.1 hcU
  have hTen := folded_emission_no_overflow (T u L) L 4 hi4 hT.2.2.2.1 hcT
  have hRen := folded_emission_no_overflow (R u L) L 4 hi4 hR.2.2.2.1 hcR
  simp only [hidx4, hUl4] at hUen
  simp only [hidx4, hPorts.1] at hTen
  simp only [hidx4, hRl4, Nat.add_zero] at hRen
  exact fifth_scalar (u 4) (T u L 4) (R u L 4) (Q u L 4)
    (carry u (L - 5)) (carry (T u L) (L - 5)) (carry (R u L) (L - 5))
    (carry_bounded u L hu.2.2.1 (L - 5) (by omega))
    (carry_bounded (T u L) L hT.2.2.1 (L - 5) (by omega))
    (carry_bounded (R u L) L hR.2.2.1 (L - 5) (by omega))
    hUtn.symm hTtn.symm hRtn.symm hUen hTen hRen

theorem global_not_nine_fifteen_fourth_profiles
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        FifteenContinuation (columnSum p L) L ∧
        (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) := by
  obtain ⟨hExisting, p, L, hHistory⟩ :=
    global_not_nine_earlier_history t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  rcases hHistory with ⟨hp, hL, hWidth, hMap, _, _, _, hTail⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have hCT : carry (nextColumns u L) L = 0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hWL : W = L := by
    have hZero : (iterPairs u L 3).1 = L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    omega
  have hQMap : ∀ i, i < L → Q u L i = columnSum g W i := by
    intro i hi
    have hm := hMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  have hQ0 : Q u L 0 = 11 := (hQMap 0 (by omega)).trans hEleven
  have hPhysical := fifteen_fourth_fifth_profiles u L hu (by omega)
    hcU hcT hcR hQ0 hPrefix hFifteen
  refine ⟨hPhysical, ?_⟩
  intro hFourteen
  rcases hPhysical.2.2.2 hFourteen with hSmall | hLarge
  · exact hSmall
  · exfalso
    have hQ3 : Q u L 3 = 18 := by
      rcases hPhysical.2.2.1 with hA | hB | hC | hD
      · have hx := hA.1
        omega
      · have hx := hB.1
        omega
      · have hx := hC.1
        omega
      · exact hD.2.2.2.2.1
    have hQ4 : Q u L 4 = 18 := hLarge.2.2.2.1
    have hG3 : columnSum g W 3 = 18 :=
      (hQMap 3 (by omega)).symm.trans hQ3
    have hG4 : columnSum g W 4 = 18 :=
      (hQMap 4 (by omega)).symm.trans hQ4
    rcases hK3 with ⟨_, _, hg, hgrow, _, hfull, _⟩
    have hAdmG :=
      NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) g W hg
    have hEmit := adjacent_eighteens_grow (columnSum g W) W hAdmG
      (by omega) hgrow hG3 hG4
    have hIncomingWidth := hfull.previous.original.entry.incoming_width
    have hIncoming := hfull.previous.original.entry.incoming_columns 4 (by omega)
    have hE4 : columnSum e ell 4 = 18 := hIncoming.symm.trans hEmit
    have hProfile :=
      hfull.previous.original.entry.full.profiled.three (by rfl) 4 (by omega)
    exact hProfile.2.2.2.2.2 hE4

#print axioms fifteen_fourth_fifth_profiles
#print axioms global_not_nine_fifteen_fourth_profiles
end Direct196Nongrowth.K3NotNineFifteenFourthProfiles
