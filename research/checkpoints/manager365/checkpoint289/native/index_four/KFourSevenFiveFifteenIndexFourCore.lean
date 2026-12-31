import P196.Foundations.LychrelDigitSums

/-!
Exact remaining index4 system, including all three retained T forks.
The numerical certificates below prove only local scalar compatibility.
They assert no symmetric word, canonical orbit, history, or global occurrence.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore

set_option autoImplicit false
set_option Elab.async false

def IndexFourSystem
    (t2 t3 zT bT2 bT3 : Nat) (t s r p w : Nat)
    (sigma cT cS cR cP cW : Nat) (bT bP bW dT dS dR dP dW : Nat) : Prop :=
  t ≤ 18 ∧ s ≤ 18 ∧ r ≤ 18 ∧ p ≤ 18 ∧ w ≤ 18 ∧
    zT ≤ 1 ∧ bT2 ≤ 1 ∧ bT3 ≤ 1 ∧ sigma ≤ 1 ∧
    cT ≤ 1 ∧ cS ≤ 1 ∧ cR ≤ 1 ∧ cP ≤ 1 ∧ cW ≤ 1 ∧
    bT ≤ 1 ∧ bP ≤ 1 ∧ bW ≤ 1 ∧
    dT ≤ 1 ∧ dS ≤ 1 ∧ dR ≤ 1 ∧ dP ≤ 1 ∧ dW ≤ 1 ∧
    sigma = (t3 + zT) / 10 ∧ bT3 = (t3 + bT) / 10 ∧
    8 + 10 * (sigma + bT2) = t3 + t2 + zT + bT3 ∧
    ((t2 = 8 ∧ t3 = 0 ∧ zT = 0 ∧ sigma = 0 ∧ bT2 = 0 ∧ bT3 = 0) ∨
      (t2 = 17 ∧ t3 = 0 ∧ zT = 1 ∧ sigma = 0 ∧ bT2 = 1 ∧ bT3 = 0) ∨
      (t2 = 17 ∧ t3 = 9 ∧ zT = 1 ∧ sigma = 1 ∧ bT2 = 1 ∧ bT3 = 1 ∧ bT = 1)) ∧
    cT = (t + sigma) / 10 ∧ cS = s / 10 ∧
    cR = (r + 1) / 10 ∧ cP = (p + 1) / 10 ∧ cW = (w + 1) / 10 ∧
    bT = (t + dT) / 10 ∧ 1 = (s + dS) / 10 ∧
    1 = (r + dR) / 10 ∧ bP = (p + dP) / 10 ∧ bW = (w + dW) / 10 ∧
    s + 10 * (cT + bT3) = t + t3 + sigma + bT ∧
    r + 10 * (cS + 1) = 2 * s + dS ∧
    p + 10 * (cR + 1) = 2 * r + 1 + dR ∧
    w + 10 * (cP + 1) = p + 19 + bP

#print axioms IndexFourSystem

private theorem reduced_growing
    (s c b3 t t3 sigma b : Nat)
    (hoff : t3 + sigma = 10 * b3)
    (he : s + 10 * (c + b3) = t + t3 + sigma + b) :
    s + 10 * c = t + b := by omega

private theorem small_output
    (t sigma b s c : Nat) (hSigma : sigma ≤ 1) (hb : b ≤ 1)
    (hc : c = (t + sigma) / 10) (he : s + 10 * c = t + b) :
    s ≤ 10 := by omega

private theorem reflected_pair
    (s r cS cR dS dR : Nat) (hs : s ≤ 10)
    (bdS : dS ≤ 1) (bdR : dR ≤ 1)
    (hCS : cS = s / 10) (hCR : cR = (r + 1) / 10)
    (hBS : 1 = (s + dS) / 10) (hBR : 1 = (r + dR) / 10)
    (he : r + 10 * (cS + 1) = 2 * s + dS) :
    s = 9 ∧ r = 9 ∧ cS = 0 ∧ cR = 1 ∧ dS = 1 ∧ dR = 1 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem upper_pair
    (p w cP cW bP bW dP dW : Nat) (bdP : dP ≤ 1) (bdW : dW ≤ 1)
    (hp : p + 20 = 20) (hCP : cP = (p + 1) / 10)
    (hCW : cW = (w + 1) / 10)
    (hBP : bP = (p + dP) / 10) (hBW : bW = (w + dW) / 10)
    (he : w + 10 * (cP + 1) = p + 19 + bP) :
    p = 0 ∧ w = 9 ∧ cP = 0 ∧ cW = 1 ∧ bP = 0 ∧ bW = dW := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem source_fourth_cases
    (t sigma cT bT dT : Nat)
    (ht : t ≤ 18) (hSigma : sigma ≤ 1) (hb : bT ≤ 1) (hd : dT ≤ 1)
    (hC : cT = (t + sigma) / 10) (hB : bT = (t + dT) / 10)
    (he : 9 + 10 * cT = t + bT) (hOne : sigma = 1 → bT = 1) :
    (t = 9 ∧ sigma = 0 ∧ cT = 0 ∧ bT = 0 ∧ dT = 0) ∨
      (t = 18 ∧ cT = 1 ∧ bT = 1) := by
  have hCarryCases : cT = 0 ∨ cT = 1 := by omega
  have hBackCases : bT = 0 ∨ bT = 1 := by omega
  rcases hBackCases with hBackZero | hBackOne
  · rcases hCarryCases with hCarryZero | hCarryOne
    · have htNine : t = 9 := by omega
      have hSigmaZero : sigma = 0 := by
        by_cases hSigmaOne : sigma = 1
        · have hForced := hOne hSigmaOne
          omega
        · omega
      have hdZero : dT = 0 := by
        have hDCases : dT = 0 ∨ dT = 1 := by omega
        rcases hDCases with hDZero | hDOne
        · exact hDZero
        · have hBad := hB
          rw [hBackZero, htNine, hDOne] at hBad
          omega
      exact Or.inl ⟨htNine, hSigmaZero, hCarryZero, hBackZero, hdZero⟩
    · omega
  · rcases hCarryCases with hCarryZero | hCarryOne
    · have htEight : t = 8 := by omega
      have hBad := hB
      rw [hBackOne, htEight] at hBad
      omega
    · exact Or.inr ⟨by omega, hCarryOne, hBackOne⟩

theorem index_four_system_restriction
    (t2 t3 zT bT2 bT3 : Nat) (t s r p w : Nat)
    (sigma cT cS cR cP cW : Nat) (bT bP bW dT dS dR dP dW : Nat)
    (h : IndexFourSystem t2 t3 zT bT2 bT3 t s r p w sigma cT cS cR cP cW bT bP bW dT dS dR dP dW) :
    s = 9 ∧ r = 9 ∧ p = 0 ∧ w = 9 ∧
      cS = 0 ∧ cR = 1 ∧ cP = 0 ∧ cW = 1 ∧
      dS = 1 ∧ dR = 1 ∧ bP = 0 ∧ bW = dW ∧
      ((t = 9 ∧ sigma = 0 ∧ cT = 0 ∧ bT = 0 ∧ dT = 0) ∨
        (t = 18 ∧ cT = 1 ∧ bT = 1)) := by
  rcases h with
    ⟨ht, hs, hr, hp, hw, bzT, bbT2, bbT3, bSigma,
      bcT, bcS, bcR, bcP, bcW, bbT, bbP, bbW, bdT, bdS, bdR, bdP, bdW,
      hSigma, hBT3, hOld, hForks, hCT, hCS, hCR, hCP, hCW,
      hBT, hBS, hBR, hBP, hBW, hTS, hSR, hRP, hPW⟩
  have hOffset : t3 + sigma = 10 * bT3 := by
    rcases hForks with hA | hB | hC
    · omega
    · omega
    · omega
  have hOne : sigma = 1 → bT = 1 := by
    intro hOne
    rcases hForks with hA | hB | hC
    · omega
    · omega
    · exact hC.2.2.2.2.2.2
  have hTS' := reduced_growing s cT bT3 t t3 sigma bT hOffset hTS
  have hSmall := small_output t sigma bT s cT bSigma bbT hCT hTS'
  have hPair := reflected_pair s r cS cR dS dR hSmall bdS bdR hCS hCR hBS hBR hSR
  rcases hPair with ⟨hsNine, hrNine, hcsZero, hcrOne, hdsOne, hdrOne⟩
  have hpEq : p + 20 = 20 := by
    simpa only [hcrOne, hrNine, hdrOne, Nat.reduceAdd, Nat.reduceMul] using hRP
  have hUpper := upper_pair p w cP cW bP bW dP dW bdP bdW hpEq hCP hCW hBP hBW hPW
  have hSource := source_fourth_cases t sigma cT bT dT ht bSigma bbT bdT hCT hBT
    (by simpa only [hsNine] using hTS') hOne
  exact ⟨hsNine, hrNine, hUpper.1, hUpper.2.1,
    hcsZero, hcrOne, hUpper.2.2.1, hUpper.2.2.2.1,
    hdsOne, hdrOne, hUpper.2.2.2.2.1, hUpper.2.2.2.2.2, hSource⟩

#print axioms index_four_system_restriction

theorem first_fork_index_four_feasible :
    IndexFourSystem 8 0 0 0 0 9 9 9 0 9 0 0 0 1 0 1 0 0 0 0 1 1 0 0 := by
  unfold IndexFourSystem
  decide

#print axioms first_fork_index_four_feasible

theorem second_fork_index_four_feasible :
    IndexFourSystem 17 0 1 1 0 9 9 9 0 9 0 0 0 1 0 1 0 0 0 0 1 1 0 0 := by
  unfold IndexFourSystem
  decide

#print axioms second_fork_index_four_feasible

theorem third_fork_index_four_feasible :
    IndexFourSystem 17 9 1 1 1 18 9 9 0 9 1 1 0 1 0 1 1 0 0 0 1 1 0 0 := by
  unfold IndexFourSystem
  decide

#print axioms third_fork_index_four_feasible

end Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore
