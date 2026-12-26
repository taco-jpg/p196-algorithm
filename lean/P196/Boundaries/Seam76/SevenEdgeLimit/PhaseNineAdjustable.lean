import P196.Boundaries.Seam76.FiveEdgeLimit.PhaseTen

namespace N76FlexibleCaps
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

/-! The phase9 construction is extended to terminals5 through7. Existing
terminal5 and variable-width arithmetic is attributed to PhaseNine; this extension
retains the actual variable terminal and does not assert phase10 acceptance. -/

private theorem tailTenOut_bound (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    ∀ x ∈ tailTenOut A, x ≤ 18 := by
  have cl := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have cr := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hl : ∀ x ∈ (norm 10 A 1).1 ++ [(norm 10 A 1).2], x < 10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) A 1 x hx
    · have hx' : x = (norm 10 A 1).2 := List.mem_singleton.mp hx
      omega
  have hr : ∀ x ∈ (7 + (norm 10 A.reverse 1).2) :: (norm 10 A.reverse 1).1.reverse, x < 10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) A.reverse 1 x (List.mem_reverse.mp hx)
  intro x hx
  change x ∈ List.zipWith (· + ·) _ _ at hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := hl a ha
  have hb' := hr b hb
  change a+b=x at hx
  omega

theorem adjustable_phase9_shape (z : Nat) (hz5 : 5 ≤ z) (hz7 : z ≤ 7) (K : List Nat) (hK : ∀ x ∈ K, x ≤ 18) :
    ∃ D : List Nat, D.length = K.length + 1 ∧ (∀ x ∈ D, x ≤ 18) ∧
      tailTenOut (tailOutCore 16 z K) =
        (11 + (norm 10 K.reverse 0).2) :: (D ++ [2*z + (norm 10 K 1).2 - 8]) := by
  let c := (norm 10 K 1).2
  let e := (norm 10 K.reverse 0).2
  let R := List.zipWith (· + ·) (norm 10 K 1).1 (norm 10 K.reverse 0).1.reverse
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) K 1 hK (by decide)
  have he : e ≤ 1 := norm_carry_le_one 10 (by decide) K.reverse 0
    (fun x hx => hK x (List.mem_reverse.mp hx)) (by decide)
  have hlR : R.length = K.length := by simp [R, norm_length]
  have hA : tailOutCore 16 z K = (12 + e) :: (R ++ [2*z + c]) := by
    unfold tailOutCore
    rw [List.zipWith_cons_cons, List.zipWith_append (by simp [norm_length])]
    have hm : (16 + e) % 10 = 6 + e := by omega
    change (6 + (16 + e) % 10) :: (R ++ [z + c + z]) = _
    rw [hm]
    rw [show 6 + (6 + e) = 12 + e by omega, show z + c + z = 2*z + c by omega]
  have hbA := tailOutCore_bounded 16 z K (by omega) hK
  have hbR : ∀ x ∈ R, x ≤ 18 := by
    intro x hx
    apply hbA x
    rw [hA]
    simp [hx]
  let d := (norm 10 R 1).2
  let f := (norm 10 R.reverse 1).2
  have hd : d ≤ 1 := norm_carry_le_one 10 (by decide) R 1 hbR (by decide)
  have hf : f ≤ 1 := norm_carry_le_one 10 (by decide) R.reverse 1
    (fun x hx => hbR x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (tailOutCore 16 z K) 1 =
      ((3 + e) :: ((norm 10 R 1).1 ++ [2*z + c + d - 10]), 1) := by
    rw [hA]
    have hd0 : (12 + e + 1) / 10 = 1 := by omega
    have hm0 : (12 + e + 1) % 10 = 3 + e := by omega
    have hd1 : (2*z + c + d) / 10 = 1 := by omega
    have hm1 : (2*z + c + d) % 10 = 2*z + c + d - 10 := by omega
    simp only [norm, hd0, hm0, norm_append]
    change ((3 + e) :: ((norm 10 R 1).1 ++ [(2*z + c + d) % 10]), (2*z + c + d) / 10) = _
    rw [hd1, hm1]
  have hhigh : norm 10 (tailOutCore 16 z K).reverse 1 =
      ((2*z + c + 1 - 10) :: ((norm 10 R.reverse 1).1 ++ [2 + e + f]), 1) := by
    rw [hA]
    have hd0 : (2*z + c + 1) / 10 = 1 := by omega
    have hm0 : (2*z + c + 1) % 10 = 2*z + c + 1 - 10 := by omega
    have hd1 : (12 + e + f) / 10 = 1 := by omega
    have hm1 : (12 + e + f) % 10 = 2 + e + f := by omega
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.cons_append, List.nil_append]
    simp only [norm, hd0, hm0, norm_append]
    change ((2*z + c + 1 - 10) :: ((norm 10 R.reverse 1).1 ++ [(12 + e + f) % 10]), (12 + e + f) / 10) = _
    rw [hd1, hm1]
  let X := (norm 10 R 1).1 ++ [2*z + c + d - 10]
  let Y := (2 + e + f) :: (norm 10 R.reverse 1).1.reverse
  let D := List.zipWith (· + ·) X Y
  have hX : X.length = K.length + 1 := by simp [X, norm_length, hlR]
  have hY : Y.length = K.length + 1 := by simp [Y, norm_length, hlR]
  have hform : tailTenOut (tailOutCore 16 z K) = (11 + e) :: (D ++ [2*z + c - 8]) := by
    unfold tailTenOut
    rw [hlow, hhigh]
    simp only [Prod.fst, Prod.snd, List.reverse_cons, List.reverse_append,
      List.reverse_nil, List.cons_append, List.nil_append, List.append_assoc]
    rw [show (norm 10 R 1).1 ++ [2*z + c + d - 10, 1] = X ++ [1] by simp [X]]
    change List.zipWith (· + ·) ((3 + e) :: (X ++ [1])) (8 :: (Y ++ [2*z + c + 1 - 10])) = _
    rw [List.zipWith_cons_cons, List.zipWith_append (hX.trans hY.symm)]
    change ((3 + e) + 8) :: (D ++ [1 + (2*z + c + 1 - 10)]) = _
    rw [show 3 + e + 8 = 11 + e by omega, show 1 + (2*z + c + 1 - 10) = 2*z + c - 8 by omega]
  refine ⟨D, ?_, ?_, hform⟩
  · simp only [D, List.length_zipWith, hX, hY, Nat.min_self]
  · have hb := tailTenOut_bound _ hbA
    intro x hx
    apply hb x
    rw [hform]
    simp [hx]

theorem phase9_after_adjustable_tail (z : Nat) (hz5 : 5 ≤ z) (hz7 : z ≤ 7)
    (K : List Nat) (hK : ∀ x ∈ K, x ≤ 18) :
    mwedgeOK 10 (localEdge 9 (tailTenOut (tailOutCore 16 z K))
      (oddNineOut (tailTenOut (tailOutCore 16 z K)))) = true := by
  obtain ⟨D,hlen,hD,hform⟩ := adjustable_phase9_shape z hz5 hz7 K hK
  have hc := norm_carry_le_one 10 (by decide) K 1 hK (by decide)
  have he := norm_carry_le_one 10 (by decide) K.reverse 0
    (fun x hx => hK x (List.mem_reverse.mp hx)) (by decide)
  rw [hform]
  exact phase9_head_tail_accepted _ _ D (by omega) (by omega) (by omega) hD

#print axioms adjustable_phase9_shape
#print axioms phase9_after_adjustable_tail
end N76FlexibleCaps
