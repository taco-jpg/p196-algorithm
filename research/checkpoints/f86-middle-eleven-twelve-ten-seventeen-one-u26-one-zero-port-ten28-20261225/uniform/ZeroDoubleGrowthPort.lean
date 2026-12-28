import SeventeenOneU26OneQ28TwoScalar30

namespace P196.Research.ZeroDoubleGrowthPort
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneU26OneQ28TwoScalar30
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

private theorem finite_zero_port : ∀ (x y : Fin 19) (a b c : Fin 2),
    b.val = (nextP30 x.val y.val a.val + c.val) / 10 →
    ((1 ≤ nextU29 x.val y.val a.val b.val ∧ nextU29 x.val y.val a.val b.val ≤ 8) →
      nextU30 x.val y.val a.val b.val ≤ nextU29 x.val y.val a.val b.val + 10) ∧
    ((3 ≤ nextU29 x.val y.val a.val b.val ∧ nextU29 x.val y.val a.val b.val ≤ 8) →
      nextU29 x.val y.val a.val b.val + 1 ≤ nextU30 x.val y.val a.val b.val) ∧
    (nextU29 x.val y.val a.val b.val = 9 → 16 ≤ nextU30 x.val y.val a.val b.val) := by
  decide

private theorem zero_port_scalar (x y a b c u v : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : b = (nextP30 x y a + c) / 10)
    (hu : u = nextU29 x y a b) (hv : v = nextU30 x y a b) :
    ((1 ≤ u ∧ u ≤ 8) → v ≤ u + 10) ∧
    ((3 ≤ u ∧ u ≤ 8) → u + 1 ≤ v) ∧ (u = 9 → 16 ≤ v) := by
  have h := finite_zero_port ⟨x,Nat.lt_succ_of_le hx⟩ ⟨y,Nat.lt_succ_of_le hy⟩
    ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ he
  simpa only [← hu,← hv] using h

theorem same_zero_double_growth_port (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 = 9) (hAi : A i = 10) (hAl : carry A (i + 1) = 1)
    (hPi : P i = 0) (hPl : carry P (i + 1) = 0) (hUpos : 0 < U (i + 1)) :
    i + 2 < V ∧
    ((1 ≤ U (i + 1) ∧ U (i + 1) ≤ 8) → U (i + 2) ≤ U (i + 1) + 10) ∧
    ((3 ≤ U (i + 1) ∧ U (i + 1) ≤ 8) → U (i + 1) + 1 ≤ U (i + 2)) ∧
    (U (i + 1) = 9 → 16 ≤ U (i + 2)) := by
  have hiW : i + 1 < W := by rw [hWV]; exact Nat.lt.step hi
  have ph2b := row_bit P W (W - (i + 2)) hP (Nat.sub_le W (i + 2))
  have p1emit : P (i + 1) = (A (i + 1) + 1) % 10 + (10 + carry A (V - (i + 1))) % 10 := by
    simpa only [hAP (i + 1) (Nat.lt.step hi),hAl,hAi] using row_grow A V i hA hi hGrowA
  have u1emit : U (i + 1) = P (i + 1) % 10 + carry P (W - (i + 1)) % 10 := by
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
      have p1 : P (i + 1) = 0 := by simpa only [a1,ah1] using p1emit
      have ph1 : carry P (W - (i + 1)) = 0 := by
        have he := row_high P W (i + 1) hP hiW
        rw [p1,Nat.zero_add] at he
        exact he.trans (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt ph2b (by decide : 1 < 10)))
      have u1 : U (i + 1) = 0 := by simpa only [p1,ph1] using u1emit
      rw [u1] at hUpos
      exact False.elim (Nat.lt_irrefl 0 hUpos)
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
  have p1 : P (i + 1) = nextP29 (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3))) := by
    dsimp only [nextP29]
    rw [← ah2,← ah1]
    exact p1emit
  have p2 : P (i + 2) = nextP30 (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3))) := by
    dsimp only [nextP30]
    rw [← ah2,← al2]
    simpa only [hAP (i + 2) (Nat.lt.step hi2)] using row_grow A V (i + 1) hA hi2 hGrowA
  have u1 : U (i + 1) = nextU29 (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3))) (carry P (W - (i + 2))) := by
    dsimp only [nextU29]
    rw [← p1,← ph1]
    exact u1emit
  have u2 : U (i + 2) = nextU30 (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3))) (carry P (W - (i + 2))) := by
    dsimp only [nextU30]
    rw [← p1,← p2,← pl2]
    simpa only [hPU (i + 2) (Nat.lt.step hi2W)] using row_grow P W (i + 1) hP hi2W hGrowP
  have h := zero_port_scalar (A (i + 1)) (A (i + 2)) (carry A (V - (i + 3)))
    (carry P (W - (i + 2))) (carry P (W - (i + 3))) (U (i + 1)) (U (i + 2))
    (hA.2.2.1 (i + 1) hi) (hA.2.2.1 (i + 2) hi2) ah3b ph2b ph3b
    (by simpa only [← p2] using ph2) u1 u2
  exact ⟨hi2,h⟩

#print axioms same_zero_double_growth_port
end P196.Research.ZeroDoubleGrowthPort
