import P196.Direct196Overflow.ZeroGapAFirstHit

/-! Exact fourth coefficient and actual inward carry of the complete A
nine-filled word. Carries are the existing recurrence from initial zero. -/
namespace Direct196Overflow.ZeroGapANinePort
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option Elab.async false

private theorem nine_at (q : Nat → Nat) (m i : Nat)
    (hp : wordPrefix q (m + 5) = ZeroGapAFull.nineFourteen m)
    (hi : i ≤ m) : q (i + 2) = 9 := by
  have hv := ZeroGapBWhole.prefix_value q (m + 5)
    (ZeroGapAFull.nineFourteen m) hp (i + 2) (by omega)
  have he : (ZeroGapAFull.nineFourteen m).getD (i + 2) 0 = 9 := by
    change (List.replicate (m + 1) 9 ++ [14,14]).getD i 0 = 9
    have hib : i < m + 1 := by omega
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hib)]
    simp [List.getElem?_replicate, hib]
  exact hv.trans he

private theorem run_carry (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 5) = ZeroGapAFull.nineFourteen m) :
    ∀ i, i ≤ m → DecimalDigits.carry q (i + 2) = 1 := by
  have h0 : q 0 = 14 := by
    simpa [ZeroGapAFull.nineFourteen] using
      ZeroGapBWhole.prefix_value q (m + 5)
        (ZeroGapAFull.nineFourteen m) hp 0 (by omega)
  have h1 : q 1 = 14 := by
    simpa [ZeroGapAFull.nineFourteen] using
      ZeroGapBWhole.prefix_value q (m + 5)
        (ZeroGapAFull.nineFourteen m) hp 1 (by omega)
  have htwo : DecimalDigits.carry q 2 = 1 := by
    change (q 1 + (q 0 + 0) / 10) / 10 = 1
    rw [h0,h1] <;> rfl
  intro i
  induction i with
  | zero => intro _; exact htwo
  | succ i ih =>
      intro hi
      have hc := ih (by omega)
      have hq := nine_at q m i hp (by omega)
      change (q (i + 2) + DecimalDigits.carry q (i + 2)) / 10 = 1
      rw [hq,hc] <;> rfl

/-- For the complete word of widthL=m+5, the fourth coefficient is9
and the actual carry atL-3 is1. No free inward bit is supplied. -/
theorem fourth_and_inner_carry (q : Nat → Nat) (m : Nat) (hm : 1 ≤ m)
    (hp : wordPrefix q (m + 5) = ZeroGapAFull.nineFourteen m) :
    q 3 = 9 ∧ DecimalDigits.carry q (m + 5 - 3) = 1 := by
  refine ⟨by simpa using nine_at q m 1 hp hm,?_⟩
  rw [show m + 5 - 3 = m + 2 by omega]
  exact run_carry q m hp m (Nat.le_refl _)

/-- The junction facts belong to the actual canonical word at t-2 in
the surviving complete-A first-hit branch. -/
theorem first_hit_full_A_junction (t m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 2)) f (m + 5) ∧
      wordPrefix (columnSum f (m + 5)) (m + 5) = ZeroGapAFull.nineFourteen m ∧
      columnSum f (m + 5) 3 = 9 ∧
      DecimalDigits.carry (columnSum f (m + 5)) (m + 5 - 3) = 1 := by
  obtain ⟨_,f,hf,_,hnine,_⟩ :=
    ZeroGapAFirstHit.first_hit_full_A_nine t m d ht hm hcan hp hfirst
  have hj := fourth_and_inner_carry (columnSum f (m + 5)) m hm hnine
  exact ⟨f,hf,hnine,hj.1,hj.2⟩

#print axioms fourth_and_inner_carry
#print axioms first_hit_full_A_junction

end Direct196Overflow.ZeroGapANinePort
