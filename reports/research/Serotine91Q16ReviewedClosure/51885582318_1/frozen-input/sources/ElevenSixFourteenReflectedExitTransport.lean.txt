import P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts

/-!
SAME-row reflected exits from the reviewed nine-state transport.
The next reflected bits remain the actual carries of u, T, and R.
This is a generic local statement, with no canonical index10 attachment.
The imported source and this target remain subject to original verification.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have h := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

theorem physical_reflected_five_nine_transport
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hUL : carry u i = 1) (hUB : carry u (L-i) = 0)
    (hTL : carry (nextColumns u L) i = 0)
    (hTB : carry (nextColumns u L) (L-i) = 1)
    (hui : u i ≤ 5 ∨ u i = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let eta := carry u (L-(i+1))
    let theta := carry T (L-(i+1))
    let phi := carry R (L-(i+1))
    eta ≤ 1 ∧ theta ≤ 1 ∧ phi ≤ 1 ∧
    (u i = 4 ∨ u i = 5 ∨ u i = 9) ∧
    (u i = 9 →
      eta = 0 ∧ T i = 9 ∧ theta = 1 ∧ R i = 9 ∧
      carry R (L-i) = phi ∧ carry u (i+1) = 1 ∧ carry T (i+1) = 0) ∧
    (u i = 4 → eta = 0 →
      T i = 9 ∧ R i = 9 ∧ theta = 1 ∧ carry R (L-i) = phi ∧
      carry u (i+1) = 0 ∧ carry T (i+1) = 0) ∧
    (u i = 4 → eta = 1 →
      T i = 10 ∧ R i = theta ∧ carry R (L-i) = 0 ∧
      carry u (i+1) = 0 ∧ carry T (i+1) = 1) ∧
    (u i = 5 →
      T i = 11+eta ∧ R i = 2+2*eta+theta ∧ R i ≤ 5 ∧
      carry R (L-i) = 0 ∧ carry u (i+1) = 0 ∧ carry T (i+1) = 1) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  change carry T L = 0 at hT0
  change carry T i = 0 at hTL
  change carry T (L-i) = 1 at hTB
  have wU : nextWidth u L = L := by simp [nextWidth,hU0]
  have wT : nextWidth T L = L := by simp [nextWidth,hT0]
  have hT : Admissible L T := by
    have h := NormalizationBridge.admissible_next u L hu
    simpa only [wU] using h
  have hR : Admissible L R := by
    have h := NormalizationBridge.admissible_next T L hT
    simpa only [wT] using h
  have hEta : eta ≤ 1 :=
    carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta : theta ≤ 1 :=
    carry_bounded T L hT.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi ≤ 1 :=
    carry_bounded R L hR.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have uBack := back_equation u L i hu hi
  change carry u (L-i) = (u i + eta) / 10 at uBack
  rw [hUB] at uBack
  have tBack := back_equation T L i hT hi
  change carry T (L-i) = (T i + theta) / 10 at tBack
  rw [hTB] at tBack
  have rBack := back_equation R L i hR hi
  change carry R (L-i) = (R i + phi) / 10 at rBack
  have hind : L-1-i = L-(i+1) := by omega
  have uEmit := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  rw [hind] at uEmit
  change T i = (u i + carry u i) % 10 + (u i + eta) % 10 at uEmit
  rw [hUL] at uEmit
  have tEmit := folded_emission_no_overflow T L i hi hT.2.2.2.1 hT0
  rw [hind] at tEmit
  change R i = (T i + carry T i) % 10 + (T i + theta) % 10 at tEmit
  rw [hTL] at tEmit
  simp only [Nat.add_zero] at tEmit
  have hSmallFormula : u i ≤ 5 → T i = 2*u i+1+eta := by
    intro hs
    have hm1 : (u i+1)%10 = u i+1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (u i+eta)%10 = u i+eta := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hm2] at uEmit
    omega
  have huCases : u i = 4 ∨ u i = 5 ∨ u i = 9 := by
    rcases hui with hsmall | hnine
    · have hTFormula := hSmallFormula hsmall
      have hLower : 4 ≤ u i := by omega
      omega
    · exact Or.inr (Or.inr hnine)
  refine ⟨hEta,hTheta,hPhi,huCases,?_,?_,?_,?_⟩
  · intro hnine
    have h := ElevenSixFourteenFutureEighthCuts.physical_reflected_nine_transport
      u L i hu hi hU0 hT0 hUL hUB hTL hTB (Or.inr hnine)
    exact h.2
  · intro hfour heta
    have hTFormula := hSmallFormula (by omega)
    have htNine : T i = 9 := by omega
    have htBackOne : theta = 1 := by omega
    have hrNine : R i = 9 := by omega
    have hrBackEq : carry R (L-i) = phi := by
      have hPhiCases : phi = 0 ∨ phi = 1 := by omega
      rcases hPhiCases with hzero | hone <;> omega
    have huLowNext : carry u (i+1) = 0 := by
      change (u i + carry u i) / 10 = 0
      omega
    have htLowNext : carry T (i+1) = 0 := by
      change (T i + carry T i) / 10 = 0
      omega
    exact ⟨htNine,hrNine,htBackOne,hrBackEq,huLowNext,htLowNext⟩
  · intro hfour heta
    have hTFormula := hSmallFormula (by omega)
    have htTen : T i = 10 := by omega
    have hrTheta : R i = theta := by omega
    have hrBackZero : carry R (L-i) = 0 := by omega
    have huLowNext : carry u (i+1) = 0 := by
      change (u i + carry u i) / 10 = 0
      omega
    have htLowNext : carry T (i+1) = 1 := by
      change (T i + carry T i) / 10 = 1
      omega
    exact ⟨htTen,hrTheta,hrBackZero,huLowNext,htLowNext⟩
  · intro hfive
    have hTFormula := hSmallFormula (by omega)
    have htValue : T i = 11+eta := by omega
    have hm1 : T i % 10 = 1+eta := by omega
    have hm2 : (T i+theta) % 10 = 1+eta+theta := by omega
    have hrValue : R i = 2+2*eta+theta := by omega
    have hrBound : R i ≤ 5 := by omega
    have hrBackZero : carry R (L-i) = 0 := by omega
    have huLowNext : carry u (i+1) = 0 := by
      change (u i + carry u i) / 10 = 0
      omega
    have htLowNext : carry T (i+1) = 1 := by
      change (T i + carry T i) / 10 = 1
      omega
    exact ⟨htValue,hrValue,hrBound,hrBackZero,huLowNext,htLowNext⟩

#print axioms physical_reflected_five_nine_transport
end P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport
