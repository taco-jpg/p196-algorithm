import P196.Foundations.LychrelDigitSums

namespace P196.Research.OneDoubleGrowthPort
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private def p1 (x y a : Nat) : Nat := (x + 1) % 10 + (11 + (x + (y + a) / 10) / 10) % 10
private def p2 (x y a : Nat) : Nat := (y + (x + 1) / 10) % 10 + (x + (y + a) / 10) % 10
private def u1 (x y a b : Nat) : Nat := p1 x y a % 10 + (1 + (p1 x y a + b) / 10) % 10
private def u2 (x y a b : Nat) : Nat := (p2 x y a + p1 x y a / 10) % 10 + (p1 x y a + b) % 10

private theorem finite_one_port : ∀ (x y : Fin 19) (a b c : Fin 2),
    b.val = (p2 x.val y.val a.val + c.val) / 10 →
    ((5 ≤ u1 x.val y.val a.val b.val ∧ u1 x.val y.val a.val b.val ≤ 9) →
      u1 x.val y.val a.val b.val ≤ u2 x.val y.val a.val b.val ∧
      u2 x.val y.val a.val b.val ≤ u1 x.val y.val a.val b.val + 9) ∧
    (u1 x.val y.val a.val b.val = 10 → 15 ≤ u2 x.val y.val a.val b.val) := by
  decide

private theorem one_port_scalar (x y a b c u v : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : b = (p2 x y a + c) / 10) (hu : u = u1 x y a b) (hv : v = u2 x y a b) :
    ((5 ≤ u ∧ u ≤ 9) → u ≤ v ∧ v ≤ u + 9) ∧ (u = 10 → 15 ≤ v) := by
  have h := finite_one_port ⟨x,Nat.lt_succ_of_le hx⟩ ⟨y,Nat.lt_succ_of_le hy⟩
    ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ he
  simpa only [← hu,← hv] using h

theorem same_one_double_growth_port (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 = 9) (hAi : A i = 11) (hAl : carry A (i + 1) = 1)
    (hPi : P i = 1) (hPl : carry P (i + 1) = 0) (hUpos : 5 ≤ U (i + 1)) :
    i + 2 < V ∧
    ((5 ≤ U (i + 1) ∧ U (i + 1) ≤ 9) →
      U (i + 1) ≤ U (i + 2) ∧ U (i + 2) ≤ U (i + 1) + 9) ∧
    (U (i + 1) = 10 → 15 ≤ U (i + 2)) := by
  have hiW : i + 1 < W := by rw [hWV]; exact Nat.lt.step hi
  have ph2b := row_bit P W (W - (i + 2)) hP (Nat.sub_le W (i + 2))
  have p1emit : P (i + 1) = (A (i + 1) + 1) % 10 + (11 + carry A (V - (i + 1))) % 10 := by
    simpa only [hAP (i + 1) (Nat.lt.step hi),hAl,hAi] using row_grow A V i hA hi hGrowA
  have u1emit : U (i + 1) = P (i + 1) % 10 + (1 + carry P (W - (i + 1))) % 10 := by
    simpa only [hPU (i + 1) (Nat.lt.step hiW),hPl,hPi,Nat.add_zero,Nat.zero_add] using row_grow P W i hP hiW hGrowP
  have hi2 : i + 2 < V := by
    by_cases hEq : V = i + 2
    · have a1 : A (i + 1) = 9 := by
        have he := hA.2.2.2.1 (i + 1) hi
        have hidx : V - 1 - (i + 1) = 0 := by omega
        simpa only [hidx,hA0] using he
      have al0 : carry A 0 = 0 := rfl
      have al1 : carry A 1 = 0 := by rw [row_low A 0,hA0,al0]
      have ah1 : carry A (V - (i + 1)) = 0 := by
        have hidx : V - (i + 1) = 1 := by omega
        simpa only [hidx] using al1
      have p1 : P (i + 1) = 1 := by simpa only [a1,ah1] using p1emit
      have ph1 : carry P (W - (i + 1)) = 0 := by
        have he := row_high P W (i + 1) hP hiW
        change carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 at he
        rw [p1] at he
        exact he.trans (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left ph2b 1) (by decide : 1 + 1 < 10)))
      have u1 : U (i + 1) = 2 := by simpa only [p1,ph1] using u1emit
      rw [u1] at hUpos
      omega
    · omega
  have hi2W : i + 2 < W := by rw [hWV]; exact Nat.lt.step hi2
  have ah3b := row_bit A V (V - (i + 3)) hA (Nat.sub_le V (i + 3))
  have ph3b := row_bit P W (W - (i + 3)) hP (Nat.sub_le W (i + 3))
  have ah2 : carry A (V - (i + 2)) = (A (i + 2) + carry A (V - (i + 3))) / 10 := row_high A V (i + 2) hA hi2
  have ah1 : carry A (V - (i + 1)) = (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have al2 : carry A (i + 2) = (A (i + 1) + 1) / 10 := by rw [row_low A (i + 1),hAl]
  have pl2 : carry P (i + 2) = P (i + 1) / 10 := by rw [row_low P (i + 1),hPl,Nat.add_zero]
  have ph1 : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP hiW
  have ph2 : carry P (W - (i + 2)) = (P (i + 2) + carry P (W - (i + 3))) / 10 := row_high P W (i + 2) hP hi2W
  have p1 : P (i + 1) = p1 (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3))) := by
    dsimp only [p1]
    rw [← ah2,← ah1]
    exact p1emit
  have p2 : P (i + 2) = p2 (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3))) := by
    dsimp only [p2]
    rw [← ah2,← al2]
    simpa only [hAP (i + 2) (Nat.lt.step hi2)] using row_grow A V (i + 1) hA hi2 hGrowA
  have u1 : U (i + 1) = u1 (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3))) (carry P (W - (i + 2))) := by
    dsimp only [u1]
    rw [← p1,← ph1]
    exact u1emit
  have u2 : U (i + 2) = u2 (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3))) (carry P (W - (i + 2))) := by
    dsimp only [u2]
    rw [← p1,← p2,← pl2]
    simpa only [hPU (i + 2) (Nat.lt.step hi2W)] using row_grow P W (i + 1) hP hi2W hGrowP
  have h := one_port_scalar (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3)))
    (carry P (W - (i + 2))) (carry P (W - (i + 3))) (U (i + 1)) (U (i + 2))
    (hA.2.2.1 (i + 1) hi) (hA.2.2.1 (i + 2) hi2) ah3b ph2b ph3b
    (by simpa only [← p2] using ph2) u1 u2
  exact ⟨hi2,h⟩

#print axioms same_one_double_growth_port
end P196.Research.OneDoubleGrowthPort
