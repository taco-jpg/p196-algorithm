import P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenActual
import P196.Direct196Nongrowth.Earlier000OlderSixNineSevenFourth
import P196.Direct196Nongrowth.Earlier000OlderSixNineThreeSixFifth

/-! Source-only unchanged-premise actual E/F strengthening.
The complete earlier two-predecessor result is retained. -/
namespace P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenFifthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenActual
open P196.Direct196Nongrowth.Earlier000OlderSixNineSevenFourth
open P196.Direct196Nongrowth.Earlier000OlderSixNineThreeSixFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem active_seven (L i : Nat) (hL : 7 ≤ L) (hi : i ≤ 4) :
    i < L := by omega
private theorem bits_sum_le_one (epsilon theta : Nat)
    (he : epsilon ≤ 1) (ht : theta ≤ 1)
    (hno : ¬ (epsilon = 1 ∧ theta = 1)) : epsilon+theta ≤ 1 := by omega
private theorem no_sixteen (v : Nat) (hv : v = 16) (hb : v ≤ 14) :
    False := by omega
private theorem theta_one_epsilon_zero (epsilon theta : Nat)
    (hs : epsilon+theta ≤ 1) (ht : theta = 1) : epsilon = 0 := by omega
private theorem flat_fifth_lower (v f b : Nat)
    (hf : 5 ≤ f) (hb : (f+b)/10 = 0)
    (hv : v = f%10+(f+b)%10) : 10 ≤ v := by omega

theorem actual196_twelve_eighteen_fourth_carry_bound
    (t L epsilon theta : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hepsilon : epsilon ≤ 1) (htheta : theta ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 12)
    (h1 : columnSum d L 1 = 18)
    (h2 : columnSum d L 2 = 6+9*epsilon)
    (h3 : columnSum d L 3 = 3+9*theta) :
    (2 ≤ t ∧ 7 ≤ L ∧
      ∃ f K p J,
        Canonical (orbit 196 (t-1)) f K ∧
        Admissible K (columnSum f K) ∧ K = L ∧
        nextWidth (columnSum f K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
        (carry (columnSum f K) K = 0 ∧ nextWidth (columnSum f K) K = K ∧
      (columnSum f K) 0 = 6 ∧ (columnSum f K) 1 = 9 ∧ (columnSum f K) 2 = 3+4*epsilon ∧
      (columnSum f K) 3 = 1+5*theta+10*epsilon ∧
      carry (columnSum f K) 1 = 0 ∧ carry (columnSum f K) 2 = 0 ∧ carry (columnSum f K) 3 = 0 ∧
      carry (columnSum f K) 4 = epsilon ∧
      carry (columnSum f K) (K-1) = 0 ∧ carry (columnSum f K) (K-2) = 0 ∧
      carry (columnSum f K) (K-3) = epsilon ∧ carry (columnSum f K) (K-4) = 1-theta) ∧
        Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum f K i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = L ∧
        (∀ i, i < L → (iterPairs (columnSum p J) J 2).2 i = columnSum d L i)) ∧
    epsilon+theta ≤ 1 ∧
    (theta = 1 → epsilon = 0 ∧ 10 ≤ columnSum d L 4) := by
  have hOld := actual196_twelve_eighteen_six_two_predecessors
    t L epsilon theta d hL hepsilon htheta hd h0 h1 h2 h3
  have hRetained := hOld
  obtain ⟨_hAge,hL7,f,K,p,J,_hf,haF,hKL,_hWidthF,hMapF,hRaw,
    _hp,haP,_hJK,_hJ5,_hWidthP,hMapP,hCarryP,hJ6,_hIter,_hWhole⟩ := hOld
  have hK7 : 7 ≤ K := hKL.symm ▸ hL7
  obtain ⟨hCarryF,_hFlatWidth,hF0,hF1,hF2,hF3,_hlF1,_hlF2,_hlF3,
    hLowF4,_hbF1,_hbF2,_hbF3,hBackF4⟩ := hRaw
  have hOut0 := (hMapP 0 (active_seven K 0 hK7 (by decide))).trans hF0
  have hOut1 := (hMapP 1 (active_seven K 1 hK7 (by decide))).trans hF1
  have hSum : epsilon+theta ≤ 1 := by
    apply bits_sum_le_one epsilon theta hepsilon htheta
    intro hBoth
    have hEOne := hBoth.1
    have hTOne := hBoth.2
    have hOut2 : nextColumns (columnSum p J) J 2 = 7 := by
      simpa only [hEOne,Nat.mul_one,Nat.reduceAdd] using
        (hMapP 2 (active_seven K 2 hK7 (by decide))).trans hF2
    have hBound := growing_six_nine_seven_fourth_le_fourteen
      (columnSum p J) J haP (Nat.le_trans (by decide : 4 ≤ 6) hJ6)
      hCarryP hOut0 hOut1 hOut2
    have hF3Bound : columnSum f K 3 ≤ 14 := by
      simpa only [hMapP 3 (active_seven K 3 hK7 (by decide))] using hBound
    have hSixteen : columnSum f K 3 = 16 := by
      simpa only [hEOne,hTOne,Nat.mul_one,Nat.reduceAdd] using hF3
    exact no_sixteen _ hSixteen hF3Bound
  refine ⟨hRetained,hSum,?_⟩
  intro hTOne
  have hEZero := theta_one_epsilon_zero epsilon theta hSum hTOne
  have hOut2 : nextColumns (columnSum p J) J 2 = 3 := by
    simpa only [hEZero,Nat.mul_zero,Nat.add_zero] using
      (hMapP 2 (active_seven K 2 hK7 (by decide))).trans hF2
  have hOut3 : nextColumns (columnSum p J) J 3 = 6 := by
    simpa only [hEZero,hTOne,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using
      (hMapP 3 (active_seven K 3 hK7 (by decide))).trans hF3
  have hLower := growing_six_nine_three_six_fifth_ge_five
    (columnSum p J) J haP (Nat.le_trans (by decide : 5 ≤ 6) hJ6)
    hCarryP hOut0 hOut1 hOut2 hOut3
  have hF4Lower : 5 ≤ columnSum f K 4 := by
    simpa only [hMapP 4 (active_seven K 4 hK7 (by decide))] using hLower
  have hLowZero : carry (columnSum f K) 4 = 0 := hLowF4.trans hEZero
  have hBackZero : carry (columnSum f K) (K-4) = 0 := by
    simpa only [hTOne,Nat.sub_self] using hBackF4
  have hTransition := folded_carry_transition (columnSum f K) K 4
    (active_seven K 4 hK7 (by decide)) haF.2.2.2.1
  have hQuotient : (columnSum f K 4+carry (columnSum f K) (K-5))/10 = 0 := by
    simpa only [hBackZero,Nat.sub_sub,Nat.reduceAdd] using hTransition.2.symm
  have hEmit := folded_emission_no_overflow (columnSum f K) K 4
    (active_seven K 4 hK7 (by decide)) haF.2.2.2.1 hCarryF
  have hEmission : columnSum d L 4 =
      (columnSum f K 4)%10+
        (columnSum f K 4+carry (columnSum f K) (K-5))%10 := by
    simpa only [hMapF 4 (active_seven L 4 hL7 (by decide)),
      hLowZero,Nat.add_zero,Nat.sub_sub,Nat.reduceAdd] using hEmit
  exact ⟨hEZero,flat_fifth_lower _ _ _ hF4Lower hQuotient hEmission⟩

#print axioms actual196_twelve_eighteen_fourth_carry_bound
end P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenFifthBound
