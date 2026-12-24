import P196.Direct196Overflow.ASecondZeroSurvivors

/-!
A local middle-column obstruction for the SAME overflow/nonoverflow history.
Two innermost first-half coefficients in {5,14} force two middle coefficients10
in the actual overflowing image, and then centre2 in its nongrowing image.
No trajectory or inverse census is evaluated.
-/
namespace Direct196Overflow.AZeroTailBinaryCenter
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem fixed_carry (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L)
    (hv : q i = 5 ∨ q i = 14) :
    DecimalDigits.carry q (i + 1) = q i / 10 := by
  have hb := carry_bounded q L ha.2.2.1 i (by omega)
  change (q i + DecimalDigits.carry q i) / 10 = q i / 10
  rcases hv with h5 | h14
  · rw [h5]
    omega
  · rw [h14]
    omega

/-- Both middle coefficients of the actual overflowing image are10.
The reflected high carry is computed from the SAME source row. -/
theorem middle_pair_ten (q : Nat → Nat) (k : Nat)
    (hk : 2 ≤ k) (ha : Admissible (2 * k) q)
    (hc : DecimalDigits.carry q (2 * k) = 1)
    (hA : q (k - 2) = 5 ∨ q (k - 2) = 14)
    (hB : q (k - 1) = 5 ∨ q (k - 1) = 14) :
    nextColumns q (2 * k) (k - 1) = 10 ∧
    nextColumns q (2 * k) k = 10 := by
  have hqk : q k = q (k - 1) := by
    have hs := ha.2.2.2.1 k (by omega)
    simpa only [show 2 * k - 1 - k = k - 1 by omega] using hs
  have hqk1 : q (k + 1) = q (k - 2) := by
    have hs := ha.2.2.2.1 (k + 1) (by omega)
    simpa only [show 2 * k - 1 - (k + 1) = k - 2 by omega] using hs
  have cA : DecimalDigits.carry q (k - 1) = q (k - 2) / 10 := by
    have h := fixed_carry q (2 * k) (k - 2) ha (by omega) hA
    simpa only [show k - 2 + 1 = k - 1 by omega] using h
  have cB : DecimalDigits.carry q k = q (k - 1) / 10 := by
    have h := fixed_carry q (2 * k) (k - 1) ha (by omega) hB
    simpa only [show k - 1 + 1 = k by omega] using h
  have cC : DecimalDigits.carry q (k + 1) = q (k - 1) / 10 := by
    have hv : q k = 5 ∨ q k = 14 := by rw [hqk]; exact hB
    have h := fixed_carry q (2 * k) k ha (by omega) hv
    simpa only [hqk] using h
  have hn := folded_emission_overflow q (2 * k) (k - 1) (by omega) hc
  rw [show 2 * k - (k - 1) = k + 1 by omega] at hn
  simp only [extended,if_pos (show k + 1 < 2 * k by omega),output,
    hqk1,cA,cC] at hn
  have hm := folded_emission_overflow q (2 * k) k (by omega) hc
  rw [show 2 * k - k = k by omega] at hm
  simp only [extended,if_pos (show k < 2 * k by omega),output,hqk,cB] at hm
  rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    constructor <;>
    simp only [hA,hB,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd] at hn hm <;>
    assumption

/-- The SAME odd-width next row has centre2 after its nongrowing step. -/
theorem two_step_center_two (q r : Nat → Nat) (k : Nat)
    (hk : 2 ≤ k)
    (hq : Admissible (2 * k) q) (hr : Admissible (2 * k + 1) r)
    (hcq : DecimalDigits.carry q (2 * k) = 1)
    (hcr : DecimalDigits.carry r (2 * k + 1) = 0)
    (hnext : ∀ i, i < 2 * k + 1 → nextColumns q (2 * k) i = r i)
    (hA : q (k - 2) = 5 ∨ q (k - 2) = 14)
    (hB : q (k - 1) = 5 ∨ q (k - 1) = 14) :
    nextColumns r (2 * k + 1) k = 2 := by
  obtain ⟨hn,hm⟩ := middle_pair_ten q k hk hq hcq hA hB
  have rn : r (k - 1) = 10 := (hnext (k - 1) (by omega)).symm.trans hn
  have rm : r k = 10 := (hnext k (by omega)).symm.trans hm
  have hb := carry_bounded r (2 * k + 1) hr.2.2.1 (k - 1) (by omega)
  have ck : DecimalDigits.carry r k = 1 := by
    have h : DecimalDigits.carry r ((k - 1) + 1) = 1 := by
      change (r (k - 1) + DecimalDigits.carry r (k - 1)) / 10 = 1
      rw [rn]
      omega
    simpa only [show k - 1 + 1 = k by omega] using h
  have he := folded_emission_no_overflow r (2 * k + 1) k
    (by omega) hr.2.2.2.1 hcr
  simpa only [show 2 * k + 1 - 1 - k = k by omega,rm,ck,
    Nat.reduceAdd,Nat.reduceMod] using he

/-- A binary third row cannot arise from this exact two-step history. -/
theorem binary_two_step_impossible (q r s : Nat → Nat) (k : Nat)
    (hk : 2 ≤ k)
    (hq : Admissible (2 * k) q) (hr : Admissible (2 * k + 1) r)
    (hcq : DecimalDigits.carry q (2 * k) = 1)
    (hcr : DecimalDigits.carry r (2 * k + 1) = 0)
    (hnext : ∀ i, i < 2 * k + 1 → nextColumns q (2 * k) i = r i)
    (hafter : ∀ i, i < 2 * k + 1 → nextColumns r (2 * k + 1) i = s i)
    (hbinary : ∀ i, i < 2 * k + 1 → s i = 0 ∨ s i = 11)
    (hA : q (k - 2) = 5 ∨ q (k - 2) = 14)
    (hB : q (k - 1) = 5 ∨ q (k - 1) = 14) : False := by
  have he := two_step_center_two q r k hk hq hr hcq hcr hnext hA hB
  have hs : s k = 2 := (hafter k (by omega)).symm.trans he
  rcases hbinary k (by omega) with h0 | h11 <;> omega

private theorem tail_values (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
      change (List.replicate m 0 ++ [a,b]).getD m 0 = a
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
      change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

/-- The original binary target excludes finalL=2m+11 for every surviving
follower-zero tail, retaining both full outgoing equations. -/
theorem zero_follower_binary_width (q r s : Nat → Nat) (L m : Nat)
    (hq : Admissible (L - 1) q) (hr : Admissible L r)
    (hcq : DecimalDigits.carry q (L - 1) = 1)
    (hcr : DecimalDigits.carry r L = 0)
    (hnext : ∀ i, i < L → nextColumns q (L - 1) i = r i)
    (hafter : ∀ i, i < L → nextColumns r L i = s i)
    (hbinary : ∀ i, i < L → s i = 0 ∨ s i = 11)
    (hbase : 2 * m + 11 ≤ L)
    (hp : wordPrefix q (m + 5) ∈ ASecondZeroSurvivors.rowsZeroSurvivors m) :
    2 * m + 12 ≤ L := by
  have hv : (q (m + 3) = 5 ∨ q (m + 3) = 14) ∧
      (q (m + 4) = 5 ∨ q (m + 4) = 14) := by
    rw [(ASecondZeroSurvivors.zero_survivors_explicit m).1] at hp
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at hp
    rcases hp with h55 | h514 | h145 | h1414
    · obtain ⟨ha,hb⟩ := tail_values q m 5 5 h55
      exact ⟨Or.inl ha,Or.inl hb⟩
    · obtain ⟨ha,hb⟩ := tail_values q m 5 14 h514
      exact ⟨Or.inl ha,Or.inr hb⟩
    · obtain ⟨ha,hb⟩ := tail_values q m 14 5 h145
      exact ⟨Or.inr ha,Or.inl hb⟩
    · obtain ⟨ha,hb⟩ := tail_values q m 14 14 h1414
      exact ⟨Or.inr ha,Or.inr hb⟩
  by_cases hsmall : 2 * m + 12 ≤ L
  · exact hsmall
  · exfalso
    have hL : L = 2 * (m + 5) + 1 := by omega
    have hK : L - 1 = 2 * (m + 5) := by omega
    have hqa : Admissible (2 * (m + 5)) q := by simpa only [hK] using hq
    have hra : Admissible (2 * (m + 5) + 1) r := by simpa only [hL] using hr
    have hcqa : DecimalDigits.carry q (2 * (m + 5)) = 1 := by simpa only [hK] using hcq
    have hcra : DecimalDigits.carry r (2 * (m + 5) + 1) = 0 := by simpa only [hL] using hcr
    have hna : ∀ i, i < 2 * (m + 5) + 1 →
        nextColumns q (2 * (m + 5)) i = r i := by simpa only [hK,hL] using hnext
    have hfa : ∀ i, i < 2 * (m + 5) + 1 →
        nextColumns r (2 * (m + 5) + 1) i = s i := by simpa only [hL] using hafter
    have hba : ∀ i, i < 2 * (m + 5) + 1 → s i = 0 ∨ s i = 11 := by
      simpa only [hL] using hbinary
    have hA : q (m + 5 - 2) = 5 ∨ q (m + 5 - 2) = 14 := by
      simpa only [show m + 5 - 2 = m + 3 by omega] using hv.1
    have hB : q (m + 5 - 1) = 5 ∨ q (m + 5 - 1) = 14 := by
      simpa only [show m + 5 - 1 = m + 4 by omega] using hv.2
    exact binary_two_step_impossible q r s (m + 5) (by omega)
      hqa hra hcqa hcra hna hfa hba hA hB

#print axioms middle_pair_ten
#print axioms two_step_center_two
#print axioms binary_two_step_impossible
#print axioms zero_follower_binary_width
end Direct196Overflow.AZeroTailBinaryCenter
