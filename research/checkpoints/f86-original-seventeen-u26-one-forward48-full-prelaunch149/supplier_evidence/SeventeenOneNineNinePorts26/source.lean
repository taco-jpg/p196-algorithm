import SeventeenOneNineNineAncestor26

namespace P196.Research.SeventeenOneNineNinePorts26
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneNineNineAncestor26
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem two_family26_ports
    (pbase p k n u : Nat)
    (hn : n ≤ 1) (hk : k = (p + n) / 10)
    (hValues : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 9)
    (hFrames : (pbase = 2 ∧ p ≤ 11 ∧ u = p % 10 + 2 + k) ∨
      (pbase = 11 ∧ p ≤ 9 ∧ u = (p + 1) % 10 + 1 + k)) :
    (pbase = 2 ∧ (
      (p = 0 ∧ u = 2 ∧ k = 0) ∨
      (p = 1 ∧ u = 3 ∧ k = 0) ∨
      (p = 2 ∧ u = 4 ∧ k = 0) ∨
      (p = 7 ∧ u = 9 ∧ k = 0) ∨
      (p = 10 ∧ u = 3 ∧ k = 1) ∨
      (p = 11 ∧ u = 4 ∧ k = 1))) ∨
    (pbase = 11 ∧ (
      (p = 0 ∧ u = 2 ∧ k = 0) ∨
      (p = 1 ∧ u = 3 ∧ k = 0) ∨
      (p = 2 ∧ u = 4 ∧ k = 0) ∨
      (p = 7 ∧ u = 9 ∧ k = 0) ∨
      (p = 9 ∧ u = 1 ∧ k = 0) ∨
      (p = 9 ∧ u = 2 ∧ k = 1))) := by
  have hnCases : n = 0 ∨ n = 1 := by omega
  rcases hFrames with ⟨hpbase, hpBound, hu⟩ | ⟨hpbase, hpBound, hu⟩
  · have hpCases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨
        p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 := by omega
    subst pbase
    rcases hpCases with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases hnCases with hnCase | hnCase <;> subst p n k u <;> simp_all
  · have hpCases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨
        p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
    subst pbase
    rcases hpCases with h | h | h | h | h | h | h | h | h | h <;>
      rcases hnCases with hnCase | hnCase <;> subst p n k u <;> simp_all

theorem same_one_nine_nine_ports26
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hUValues : U 26 = 1 ∨ U 26 = 2 ∨ U 26 = 3 ∨ U 26 = 4 ∨ U 26 = 9) :
    27 ≤ V ∧ 29 ≤ L ∧ (
    (P 25 = 2 ∧ (
      (P 26 = 0 ∧ U 26 = 2 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 1 ∧ U 26 = 3 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 2 ∧ U 26 = 4 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 7 ∧ U 26 = 9 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 10 ∧ U 26 = 3 ∧ carry P (W - 26) = 1) ∨
      (P 26 = 11 ∧ U 26 = 4 ∧ carry P (W - 26) = 1))) ∨
    (P 25 = 11 ∧ (
      (P 26 = 0 ∧ U 26 = 2 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 1 ∧ U 26 = 3 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 2 ∧ U 26 = 4 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 7 ∧ U 26 = 9 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 9 ∧ U 26 = 1 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 9 ∧ U 26 = 2 ∧ carry P (W - 26) = 1)))) := by
  obtain ⟨hV27, hL29, hFrames⟩ := same_one_nine_nine_ancestor26 A P U V W L hA hP hV hWV hLW
    hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25
  have hf : (P 25 = 2 ∧ P 26 ≤ 11 ∧ U 26 = P 26 % 10 + 2 + carry P (W - 26)) ∨
      (P 25 = 11 ∧ P 26 ≤ 9 ∧ U 26 = (P 26 + 1) % 10 + 1 + carry P (W - 26)) := by
    rcases hFrames with h | h
    · rcases h with ⟨hp, _, _, _, hBound, he⟩
      exact Or.inl ⟨hp, hBound, he⟩
    · rcases h with ⟨hp, _, _, _, _, _, _, _, hBound, he⟩
      exact Or.inr ⟨hp, hBound, he⟩
  have bit := carry_bounded P W hP.2.2.1 (W - 27) (Nat.sub_le W 27)
  have he : carry P (W - 26) = (P 26 + carry P (W - 27)) / 10 := by
    have h := (folded_carry_transition P W 26 (by omega) hP.2.2.2.1).2
    have hind : W - 1 - 26 = W - 27 := by omega
    simpa only [hind] using h
  exact ⟨hV27, hL29, two_family26_ports (P 25) (P 26) (carry P (W - 26))
    (carry P (W - 27)) (U 26) bit he hUValues hf⟩

#print axioms two_family26_ports
#print axioms same_one_nine_nine_ports26
end P196.Research.SeventeenOneNineNinePorts26
