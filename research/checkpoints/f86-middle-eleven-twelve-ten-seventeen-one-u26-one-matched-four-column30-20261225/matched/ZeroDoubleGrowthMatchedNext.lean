import ZeroDoubleGrowthPort
namespace P196.Research.ZeroDoubleGrowthMatchedNext
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.ZeroDoubleGrowthPort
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

private def aBack (x b : Nat) : Nat := (x + b) / 10
private def pNext (x b : Nat) : Nat := (x + 1) % 10 + (10 + aBack x b) % 10
private def pBack (x b d : Nat) : Nat := (pNext x b + d) / 10
private def uNext (x b d : Nat) : Nat := pNext x b % 10 + pBack x b d % 10

private theorem finite_matched : ∀ (x : Fin 19) (b d : Fin 2),
    3 ≤ uNext x.val b.val d.val → uNext x.val b.val d.val ≤ 8 →
    pNext x.val b.val = uNext x.val b.val d.val ∧ pBack x.val b.val d.val = 0 ∧
    pNext x.val b.val / 10 = 0 ∧
    x.val + 1 = uNext x.val b.val d.val + 9 * aBack x.val b.val ∧
    (x.val + 1) / 10 = aBack x.val b.val := by
  decide

private theorem matched_scalar (x a b p c d u : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hd : d ≤ 1)
    (hA : a = (x + b) / 10)
    (hP : p = (x + 1) % 10 + (10 + a) % 10)
    (hC : c = (p + d) / 10) (hU : u = p % 10 + c % 10)
    (hu0 : 3 ≤ u) (hu1 : u ≤ 8) :
    p = u ∧ c = 0 ∧ p / 10 = 0 ∧ x + 1 = u + 9 * a ∧ (x + 1) / 10 = a := by
  subst a p c u
  exact finite_matched ⟨x,Nat.lt_succ_of_le hx⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨d,Nat.lt_succ_of_le hd⟩ hu0 hu1

theorem same_zero_double_growth_matched_next (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 = 9) (hAi : A i = 10) (hAl : carry A (i + 1) = 1)
    (hPi : P i = 0) (hPl : carry P (i + 1) = 0)
    (hLower : 3 ≤ U (i + 1)) (hUpper : U (i + 1) ≤ 8) :
    i + 2 < V ∧ P (i + 1) = U (i + 1) ∧ carry P (W - (i + 1)) = 0 ∧
    carry P (i + 2) = 0 ∧
    A (i + 1) + 1 = U (i + 1) + 9 * carry A (V - (i + 1)) ∧
    carry A (i + 2) = carry A (V - (i + 1)) := by
  have hPort := same_zero_double_growth_port A P U V W i hA hP hWV hi hGrowA hGrowP
    hAP hPU hA0 hAi hAl hPi hPl (Nat.lt_of_lt_of_le (by decide : 0 < 3) hLower)
  have hiW : i + 1 < W := by rw [hWV]; exact Nat.lt.step hi
  have ab := row_bit A V (V - (i + 2)) hA (Nat.sub_le V (i + 2))
  have pb := row_bit P W (W - (i + 2)) hP (Nat.sub_le W (i + 2))
  have hBackA := row_high A V (i + 1) hA hi
  have hBackP := row_high P W (i + 1) hP hiW
  have p1 : P (i + 1) = (A (i + 1) + 1) % 10 + (10 + carry A (V - (i + 1))) % 10 := by
    simpa only [hAP (i + 1) (Nat.lt.step hi),hAl,hAi] using row_grow A V i hA hi hGrowA
  have u1 : U (i + 1) = P (i + 1) % 10 + carry P (W - (i + 1)) % 10 := by
    simpa only [hPU (i + 1) (Nat.lt.step hiW),hPl,hPi,Nat.add_zero,Nat.zero_add] using row_grow P W i hP hiW hGrowP
  obtain ⟨pEq,pHigh,pDiv,aEq,aDiv⟩ := matched_scalar (A (i + 1)) (carry A (V - (i + 1)))
    (carry A (V - (i + 2))) (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (U (i + 1)) (hA.2.2.1 (i + 1) hi) ab pb
    hBackA p1 hBackP u1 hLower hUpper
  have pl2 : carry P (i + 2) = 0 := by rw [row_low P (i + 1),hPl,Nat.add_zero,pDiv]
  have al2 : carry A (i + 2) = carry A (V - (i + 1)) := by rw [row_low A (i + 1),hAl]; exact aDiv
  exact ⟨hPort.1,pEq,pHigh,pl2,aEq,al2⟩

#print axioms same_zero_double_growth_matched_next
end P196.Research.ZeroDoubleGrowthMatchedNext
