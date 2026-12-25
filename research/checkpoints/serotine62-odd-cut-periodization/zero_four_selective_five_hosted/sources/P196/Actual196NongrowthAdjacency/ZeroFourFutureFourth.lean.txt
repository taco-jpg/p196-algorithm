import P196.Foundations.LychrelDigitSums

/-! Source only; no compilation or replay is claimed.
The same admissible Q follows one growing and two nongrowing steps.
Only the actual second coefficient of the third successor is bounded.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem reflected_value (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    q (L-(i+1)) = q i := by
  have hindex : L-1-i = L-(i+1) := by omega
  simpa only [hindex] using (hq.2.2.2.1 i hi).symm

private theorem digit_with_bit (d c : Nat) (hd : d ≤ 8) (hc : c ≤ 1) :
    (d+c)/10 = 0 ∧ (d+c)%10 = d+c := by
  constructor <;> omega

private theorem four_double_bit (k : Nat) (hk : k ≤ 1) :
    4+(4+k)%10 = 8+k := by omega

private theorem fourth_prefix_bound (v e : Nat) (he : e ≤ 1) :
    v%10+4+e ≤ 14 := by
  have hm := Nat.mod_lt v (by decide : 0 < 10)
  omega

private theorem small_second_forces_carries (k l s : Nat)
    (hk : k ≤ 1) (hl : l ≤ 1)
    (hs : s = (8+k)%10+(8+k+l)%10) (hsmall : s ≤ 9) :
    k = 1 ∧ l = 1 := by
  constructor <;> omega

private theorem two_carries_force_fourth (a α b β : Nat)
    (ha : a ≤ 14) (hα : α ≤ 1) (hβ : β ≤ 1)
    (hk : (a+α)/10 = 1)
    (hb : b = a%10+(a+α)%10)
    (hl : (b+β)/10 = 1) :
    a = 9 ∨ a = 14 := by omega

private theorem original_fourth_values (v γ e a : Nat)
    (hv : v ≤ 18) (hγ : γ ≤ 1)
    (he : e = (v+γ)/10) (ha : a = v%10+4+e)
    (haCases : a = 9 ∨ a = 14) :
    v = 5 ∨ v = 9 ∨ v = 14 := by
  by_cases hsmall : v ≤ 8
  · have hv10 : v < 10 := by omega
    have he0 : e = 0 := he.trans (Nat.div_eq_of_lt (by omega))
    have hmod : v%10 = v := Nat.mod_eq_of_lt hv10
    rcases haCases with h9 | h14 <;> omega
  · by_cases hnine : v = 9
    · exact Or.inr (Or.inl hnine)
    · have hvlo : 10 ≤ v := by omega
      have hvq : v/10 = 1 := by omega
      have he1 : e = 1 := by
        rw [he]
        omega
      have hmod := Nat.mod_add_div v 10
      rw [hvq] at hmod
      rcases haCases with h9 | h14 <;> omega

private theorem growing_zero_four_prefix
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hq0 : q 0 = 11) (hq1 : q 1 = 0) (hq2 : q 2 = 4)
    (hg : carry q L = 1) :
    nextColumns q L 0 = 2 ∧
    nextColumns q L 1 = 2 ∧
    nextColumns q L 2 = 4 ∧
    nextColumns q L 3 = q 3%10+4+carry q (L-3) ∧
    carry q (L-3) = (q 3+carry q (L-4))/10 := by
  have h0 : 0 < L := by omega
  have h1 : 1 < L := by omega
  have h2 : 2 < L := by omega
  have h3 : 3 < L := by omega
  have hm1 : L-1 < L := by omega
  have hm2 : L-2 < L := by omega
  have hm3 : L-3 < L := by omega
  have h43 : (L-4)+1 = L-3 := by omega
  have h32 : (L-3)+1 = L-2 := by omega
  have h21 : (L-2)+1 = L-1 := by omega
  have high0 : q (L-1) = 11 := by
    simpa only [hq0] using reflected_value q L 0 hq h0
  have high1 : q (L-2) = 0 := by
    simpa only [hq1] using reflected_value q L 1 hq h1
  have high2 : q (L-3) = 4 := by
    simpa only [hq2] using reflected_value q L 2 hq h2
  have high3 : q (L-4) = q 3 :=
    reflected_value q L 3 hq h3
  have low0 : carry q 0 = 0 := rfl
  have low1 : carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hq0]
  have low2 : carry q 2 = 0 := by
    change (q 1+carry q 1)/10 = 0
    rw [hq1,low1]
  have low3 : carry q 3 = 0 := by
    change (q 2+carry q 2)/10 = 0
    rw [hq2,low2]
  have he : carry q (L-3) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L-3) (Nat.sub_le _ _)
  have heq : carry q (L-3) = (q 3+carry q (L-4))/10 := by
    rw [←h43]
    change (q (L-4)+carry q (L-4))/10 =
      (q 3+carry q (L-4))/10
    rw [high3]
  have carryHigh2 : carry q (L-2) = 0 := by
    rw [←h32]
    change (q (L-3)+carry q (L-3))/10 = 0
    rw [high2]
    exact (digit_with_bit 4 (carry q (L-3)) (by decide) he).1
  have carryHigh1 : carry q (L-1) = 0 := by
    rw [←h21]
    change (q (L-2)+carry q (L-2))/10 = 0
    rw [high1,carryHigh2]
  have ext0 : extended q L L = 1 := by
    simp only [extended,Nat.lt_irrefl,if_false,hg]
  have ext1 : extended q L (L-1) = 1 := by
    simp only [extended,hm1,if_true,output,high0,carryHigh1]
  have ext2 : extended q L (L-2) = 0 := by
    simp only [extended,hm2,if_true,output,high1,carryHigh2]
  have ext3 : extended q L (L-3) = 4+carry q (L-3) := by
    simpa only [extended,hm3,if_true,output,high2] using
      (digit_with_bit 4 (carry q (L-3)) (by decide) he).2
  have hA0 : nextColumns q L 0 = 2 := by
    simpa only [Nat.sub_zero,hq0,low0,Nat.add_zero,ext0] using
      folded_emission_overflow q L 0 h0 hg
  have hA1 : nextColumns q L 1 = 2 := by
    simpa only [hq1,low1,ext1] using
      folded_emission_overflow q L 1 h1 hg
  have hA2 : nextColumns q L 2 = 4 := by
    simpa only [hq2,low2,Nat.add_zero,ext2] using
      folded_emission_overflow q L 2 h2 hg
  have hA3 : nextColumns q L 3 = q 3%10+4+carry q (L-3) := by
    simpa only [low3,Nat.add_zero,ext3,Nat.add_assoc] using
      folded_emission_overflow q L 3 h3 hg
  exact ⟨hA0,hA1,hA2,hA3,heq⟩

private theorem nongrowing_two_two_four_prefix
    (A : Nat → Nat) (W : Nat) (hA : Admissible W A) (hW : 4 ≤ W)
    (hA0 : A 0 = 2) (hA1 : A 1 = 2) (hA2 : A 2 = 4)
    (hc : carry A W = 0) :
    nextColumns A W 0 = 4 ∧
    nextColumns A W 1 = 4 ∧
    nextColumns A W 2 = 8+carry A (W-3) ∧
    nextColumns A W 3 = A 3%10+(A 3+carry A (W-4))%10 ∧
    carry A (W-3) = (A 3+carry A (W-4))/10 := by
  have h0 : 0 < W := by omega
  have h1 : 1 < W := by omega
  have h2 : 2 < W := by omega
  have h3 : 3 < W := by omega
  have h43 : (W-4)+1 = W-3 := by omega
  have h32 : (W-3)+1 = W-2 := by omega
  have h21 : (W-2)+1 = W-1 := by omega
  have hr1 : W-1-1 = W-2 := by omega
  have hr2 : W-1-2 = W-3 := by omega
  have hr3 : W-1-3 = W-4 := by omega
  have high1 : A (W-2) = 2 := by
    simpa only [hA1] using reflected_value A W 1 hA h1
  have high2 : A (W-3) = 4 := by
    simpa only [hA2] using reflected_value A W 2 hA h2
  have high3 : A (W-4) = A 3 :=
    reflected_value A W 3 hA h3
  have low0 : carry A 0 = 0 := rfl
  have low1 : carry A 1 = 0 := by
    change (A 0+0)/10 = 0
    rw [hA0]
  have low2 : carry A 2 = 0 := by
    change (A 1+carry A 1)/10 = 0
    rw [hA1,low1]
  have low3 : carry A 3 = 0 := by
    change (A 2+carry A 2)/10 = 0
    rw [hA2,low2]
  have hk : carry A (W-3) ≤ 1 :=
    carry_bounded A W hA.2.2.1 (W-3) (Nat.sub_le _ _)
  have heq : carry A (W-3) = (A 3+carry A (W-4))/10 := by
    rw [←h43]
    change (A (W-4)+carry A (W-4))/10 =
      (A 3+carry A (W-4))/10
    rw [high3]
  have carryHigh2 : carry A (W-2) = 0 := by
    rw [←h32]
    change (A (W-3)+carry A (W-3))/10 = 0
    rw [high2]
    exact (digit_with_bit 4 (carry A (W-3)) (by decide) hk).1
  have carryHigh1 : carry A (W-1) = 0 := by
    rw [←h21]
    change (A (W-2)+carry A (W-2))/10 = 0
    rw [high1,carryHigh2]
  have hB0 : nextColumns A W 0 = 4 := by
    simpa only [Nat.sub_zero,hA0,low0,carryHigh1] using
      folded_emission_no_overflow A W 0 h0 hA.2.2.2.1 hc
  have hB1 : nextColumns A W 1 = 4 := by
    simpa only [hr1,hA1,low1,carryHigh2] using
      folded_emission_no_overflow A W 1 h1 hA.2.2.2.1 hc
  have hB2 : nextColumns A W 2 = 8+carry A (W-3) := by
    calc
      nextColumns A W 2 = 4+(4+carry A (W-3))%10 := by
        simpa only [hr2,hA2,low2] using
          folded_emission_no_overflow A W 2 h2 hA.2.2.2.1 hc
      _ = 8+carry A (W-3) := four_double_bit _ hk
  have hB3 : nextColumns A W 3 =
      A 3%10+(A 3+carry A (W-4))%10 := by
    simpa only [hr3,low3,Nat.add_zero] using
      folded_emission_no_overflow A W 3 h3 hA.2.2.2.1 hc
  exact ⟨hB0,hB1,hB2,hB3,heq⟩

private theorem nongrowing_four_four_second
    (B : Nat → Nat) (W : Nat) (hB : Admissible W B) (hW : 4 ≤ W)
    (hB0 : B 0 = 4) (hB1 : B 1 = 4) (hc : carry B W = 0) :
    nextColumns B W 2 = B 2%10+(B 2+carry B (W-3))%10 ∧
    carry B (W-3) = (B 3+carry B (W-4))/10 := by
  have h2 : 2 < W := by omega
  have h3 : 3 < W := by omega
  have h43 : (W-4)+1 = W-3 := by omega
  have hr2 : W-1-2 = W-3 := by omega
  have high3 : B (W-4) = B 3 :=
    reflected_value B W 3 hB h3
  have low1 : carry B 1 = 0 := by
    change (B 0+0)/10 = 0
    rw [hB0]
  have low2 : carry B 2 = 0 := by
    change (B 1+carry B 1)/10 = 0
    rw [hB1,low1]
  have hS2 : nextColumns B W 2 =
      B 2%10+(B 2+carry B (W-3))%10 := by
    simpa only [hr2,low2,Nat.add_zero] using
      folded_emission_no_overflow B W 2 h2 hB.2.2.2.1 hc
  have heq : carry B (W-3) = (B 3+carry B (W-4))/10 := by
    rw [←h43]
    change (B (W-4)+carry B (W-4))/10 =
      (B 3+carry B (W-4))/10
    rw [high3]
  exact ⟨hS2,heq⟩

/-- Same Q, actual growth Q→A, actual nongrowth A→B→S.
The one-coordinate bound on S implies this necessary list;
it is not a whole-row realization or an actual196 exclusion. -/
theorem shared_future_fourth
    (Q : Nat → Nat) (L : Nat) (hQ : Admissible L Q) (hL : 4 ≤ L)
    (hQ0 : Q 0 = 11) (hQ1 : Q 1 = 0) (hQ2 : Q 2 = 4)
    (hg : carry Q L = 1)
    (hA : carry (nextColumns Q L) (L+1) = 0)
    (hB : carry (nextColumns (nextColumns Q L) (L+1)) (L+1) = 0)
    (hS2 : nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) 2 ≤ 9) :
    Q 3 ∈ [5,9,14] := by
  let W := L+1
  let A := nextColumns Q L
  let B := nextColumns A W
  have hW : 4 ≤ W := by
    dsimp only [W]
    omega
  have h3 : 3 < L := by omega
  have hca : carry A W = 0 := hA
  have hcb : carry B W = 0 := hB
  have hsa : nextColumns B W 2 ≤ 9 := hS2
  have hAd : Admissible W A := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using
      NormalizationBridge.admissible_next Q L hQ
  have hBd : Admissible W B := by
    simpa only [nextWidth,hca,if_true] using
      NormalizationBridge.admissible_next A W hAd
  obtain ⟨hA0,hA1,hA2,hA3,hqe⟩ :=
    growing_zero_four_prefix Q L hQ hL hQ0 hQ1 hQ2 hg
  change A 3 = Q 3%10+4+carry Q (L-3) at hA3
  obtain ⟨hB0,hB1,hB2,hB3,hAe⟩ :=
    nongrowing_two_two_four_prefix A W hAd hW hA0 hA1 hA2 hca
  change B 2 = 8+carry A (W-3) at hB2
  obtain ⟨hS,hBe⟩ :=
    nongrowing_four_four_second B W hBd hW hB0 hB1 hcb
  have he : carry Q (L-3) ≤ 1 :=
    carry_bounded Q L hQ.2.2.1 (L-3) (Nat.sub_le _ _)
  have hγ : carry Q (L-4) ≤ 1 :=
    carry_bounded Q L hQ.2.2.1 (L-4) (Nat.sub_le _ _)
  have hk : carry A (W-3) ≤ 1 :=
    carry_bounded A W hAd.2.2.1 (W-3) (Nat.sub_le _ _)
  have hα : carry A (W-4) ≤ 1 :=
    carry_bounded A W hAd.2.2.1 (W-4) (Nat.sub_le _ _)
  have hl : carry B (W-3) ≤ 1 :=
    carry_bounded B W hBd.2.2.1 (W-3) (Nat.sub_le _ _)
  have hβ : carry B (W-4) ≤ 1 :=
    carry_bounded B W hBd.2.2.1 (W-4) (Nat.sub_le _ _)
  have hS' : nextColumns B W 2 =
      (8+carry A (W-3))%10+
        (8+carry A (W-3)+carry B (W-3))%10 := by
    simpa only [hB2] using hS
  obtain ⟨hk1,hl1⟩ := small_second_forces_carries
    (carry A (W-3)) (carry B (W-3)) (nextColumns B W 2) hk hl hS' hsa
  have haBound : A 3 ≤ 14 := by
    rw [hA3]
    exact fourth_prefix_bound (Q 3) (carry Q (L-3)) he
  have haCases : A 3 = 9 ∨ A 3 = 14 :=
    two_carries_force_fourth (A 3) (carry A (W-4)) (B 3) (carry B (W-4))
      haBound hα hβ (hAe.symm.trans hk1) hB3 (hBe.symm.trans hl1)
  have hvalues : Q 3 = 5 ∨ Q 3 = 9 ∨ Q 3 = 14 :=
    original_fourth_values (Q 3) (carry Q (L-4)) (carry Q (L-3)) (A 3)
      (hQ.2.2.1 3 h3) hγ hqe hA3 haCases
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hvalues

#print axioms shared_future_fourth
end P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth

