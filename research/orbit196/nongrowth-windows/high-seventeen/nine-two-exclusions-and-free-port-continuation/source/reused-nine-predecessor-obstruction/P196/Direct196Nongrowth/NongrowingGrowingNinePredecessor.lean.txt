import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Literal public extraction of the previously reviewed
private20 in be01accbe83174dfacc5bf3f40b4413cc4b4ba1a. All mathematical
declarations and proof bodies are retained; only the selected private visibility
and enclosing module change. No new arithmetic or actual196 assertion. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.NongrowingGrowingNinePredecessor

private def ScalarColumn (x l u r s : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ u ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧
  10 * u ≤ x + l ∧ x + l ≤ 10 * u + 9 ∧
  10 * r ≤ x + s ∧ x + s ≤ 10 * r + 9

private theorem scalar_column_of_equations (x l u r s o p : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hu : u ≤ 1)
    (hr : r ≤ 1) (hs : s ≤ 1) (ho : o ≤ 9) (hp : p ≤ 9)
    (hLow : o + 10 * u = x + l) (hBack : p + 10 * r = x + s) :
    ScalarColumn x l u r s := by
  refine ⟨hx, hl, hu, hr, hs, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem scalar_nongrowing_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem scalar_growing_index (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) :
    L - i + 1 = L - (i - 1) := by
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind := scalar_nongrowing_index L i
  rw [hind] at he
  exact he

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind := scalar_growing_index L i hi0 hi
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by

  exact scalar_column_of_equations
    (q i) (carry q i) (carry q (i+1))
    (backCarry q L i) (backCarry q L (i+1))
    (output q i) (backOutput q L i)
    (ha.2.2.1 i hi)
    (carry_bounded q L ha.2.2.1 i (Nat.le_of_lt hi))
    (carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi))
    (back_bit q L i ha) (back_bit q L (i+1) ha)
    (output_bounded q i) (output_bounded q (L-1-i))
    (column_equation q i) (back_column_equation q L i ha.2.2.2.1 hi)

private theorem small_reflected_one_lower (x n : Nat)
    (_hn : n≤1) (_h : 10≤x+n) : 9≤x := by
  omega

private theorem reflected_r_q_bound (r q c b : Nat)
    (hr : r≤18) (hb : b≤1)
    (hLower : 10*c≤r) (hUpper : r≤10*c+9)
    (hMap : q+10*(c+1)=2*r+b) : q≤17 := by
  omega

private theorem nine_predecessor_s_bound (q s c b t : Nat)
    (hQ : ScalarColumn q 1 c b t) (hq : q≤17)
    (hMap : s+10*(c+1)=q+10+b) : s≤8 := by
  rcases hQ with ⟨_,_,hc,hb,ht,hLowLower,hLowUpper,hBackLower,hBackUpper⟩
  omega

theorem nine_predecessor_reflected_s_incompatible
    (r q s : Nat → Nat) (N j : Nat)
    (hr : Admissible N r) (hq : Admissible N q)
    (hs : Admissible (N+1) s)
    (hj0 : 0<j) (hj : j<N)
    (hRNG : carry r N=0) (hQG : carry q N=1)
    (hRQ : ∀ k, k<N → nextColumns r N k=q k)
    (hQS : ∀ k, k<N → nextColumns q N k=s k)
    (hLR : carry r j=0) (hBR : backCarry r N j=1)
    (hLQ : carry q j=1) (hQP : q (j-1)=9)
    (hBQP : backCarry q N (j-1)=1)
    (hBS : backCarry s (N+1) j=1) : False := by
  have hRc := column_constraints r N j hr hj
  have hRMap : q j+10*(carry r (j+1)+1)=
      2*r j+backCarry r N (j+1) := by
    have h := nongrowing_balance r N j hr hj hRNG
    rw [hRQ j hj] at h
    simpa only [hLR,hBR,Nat.add_zero] using h
  have hQBound : q j≤17 :=
    reflected_r_q_bound (r j) (q j) (carry r (j+1)) (backCarry r N (j+1))
      hRc.1 hRc.2.2.2.2.1
      (by simpa only [hLR,Nat.add_zero] using hRc.2.2.2.2.2.1)
      (by simpa only [hLR,Nat.add_zero] using hRc.2.2.2.2.2.2.1)
      hRMap
  have hQc : ScalarColumn (q j) 1 (carry q (j+1))
      (backCarry q N j) (backCarry q N (j+1)) := by
    simpa only [hLQ] using column_constraints q N j hq hj
  have hQMap : s j+10*(carry q (j+1)+1)=q j+10+backCarry q N j := by
    have h := growing_balance q N j hq hj0 hj hQG
    rw [hQS j hj] at h
    simpa only [hQP,hBQP,hLQ,Nat.add_assoc] using h
  have hSUpper : s j≤8 :=
    nine_predecessor_s_bound (q j) (s j) (carry q (j+1))
      (backCarry q N j) (backCarry q N (j+1)) hQc hQBound hQMap
  have hSc := column_constraints s (N+1) j hs (Nat.lt_trans hj (Nat.lt_succ_self N))
  have hSLower : 9≤s j :=
    small_reflected_one_lower (s j) (backCarry s (N+1) (j+1))
      hSc.2.2.2.2.1
      (by simpa only [hBS,Nat.mul_one] using hSc.2.2.2.2.2.2.2.1)
  exact (Nat.not_succ_le_self 8) (Nat.le_trans hSLower hSUpper)

#print axioms P196.Direct196Nongrowth.NongrowingGrowingNinePredecessor.nine_predecessor_reflected_s_incompatible
end P196.Direct196Nongrowth.NongrowingGrowingNinePredecessor
