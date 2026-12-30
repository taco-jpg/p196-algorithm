import P196.SeamPeriod76.TerminalFiveFourEdgeChain.PhaseSevenTail

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

def oddNineOut (Q : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 Q 1).1 (norm 10 Q.reverse 0).1.reverse

private theorem frame9 :
    lowInlet 9 = 1 ∧ highInlet 9 0 = 0 ∧
      lowHead 9 0 = [5] ∧ highLeft 9 1 = [] ∧ highRight 9 0 = [5] ∧
      prefixMatches 9 1 ∧ suffixMatches 9 0 ∧
      targetLeft 9 = [] ∧ targetRight 9 = [10] := by
  have h := frames_checked ⟨9, by decide⟩
  refine ⟨congrArg Frame.lowIn h, congrArg Frame.highIn h,
    congrArg Frame.lowHead0 h, congrArg Frame.highLeft1 h, congrArg Frame.highRight0 h,
    ?_, ?_, congrArg Frame.targetLeft h, congrArg Frame.targetRight h⟩
  · exact of_decide_eq_true (congrArg Frame.prefix1 h)
  · exact of_decide_eq_true (congrArg Frame.suffix0 h)

/-- A large first coefficient and a small last coefficient supply both
required actual exits at phase9, for any bounded intervening word. -/
theorem phase9_head_tail_accepted (h z : Nat) (D : List Nat)
    (hh0 : 10 ≤ h) (hh1 : h ≤ 18) (hz : z ≤ 8)
    (hD : ∀ x ∈ D, x ≤ 18) :
    mwedgeOK 10 (localEdge 9 (h :: (D ++ [z])) (oddNineOut (h :: (D ++ [z])))) = true := by
  let Q := h :: (D ++ [z])
  have hQ : ∀ x ∈ Q, x ≤ 18 := by
    intro x hx
    simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact hh1
    · exact hD x hx
    · omega
  have hlb : ∀ x ∈ h :: D, x ≤ 18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hh1
    · exact hD x hx
  have hrb : ∀ x ∈ z :: D.reverse, x ≤ 18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hD x (List.mem_reverse.mp hx)
  have cl := norm_carry_le_one 10 (by decide) (h :: D) 1 hlb (by decide)
  have cr := norm_carry_le_one 10 (by decide) (z :: D.reverse) 0 hrb (by decide)
  have ld : (z + (norm 10 (h :: D) 1).2) / 10 = 0 := by omega
  have rd : (h + (norm 10 (z :: D.reverse) 0).2) / 10 = 1 := by omega
  have hlo : (norm 10 Q 1).2 = 0 := by
    change (norm 10 ((h :: D) ++ [z]) 1).2 = 0
    rw [norm_append]
    change (z + (norm 10 (h :: D) 1).2) / 10 = 0
    exact ld
  have hrev : Q.reverse = (z :: D.reverse) ++ [h] := by simp [Q, List.reverse_append]
  have hhi : (norm 10 Q.reverse 0).2 = 1 := by
    rw [hrev]
    rw [norm_append]
    change (h + (norm 10 (z :: D.reverse) 0).2) / 10 = 1
    exact rd
  obtain ⟨hl, hh, hlh, hhl, hhr, hp, hs, htl, htr⟩ := frame9
  have hlen : (norm 10 Q 1).1.length = (norm 10 Q.reverse 0).1.reverse.length := by
    simp [norm_length]
  have hw : middleWindow 9 Q = oddNineOut Q ++ [10] := by
    unfold middleWindow middleOut
    simp only [seamLow, seamHigh, hl, hh, hlo, hhi, hlh, hhl, hhr, List.nil_append]
    rw [List.zipWith_append hlen]
    rfl
  apply (localEdge_iff_window_variable 9 (by decide) Q _ hQ).mpr
  change prefixMatches 9 (seamHigh 9 Q).2 ∧
    middleWindow 9 Q = targetMiddle 9 (oddNineOut Q) ∧ suffixMatches 9 (seamLow 9 Q).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [seamHigh, hh, hhi] using hp
  · simpa only [targetMiddle, htl, htr, List.nil_append] using hw
  · simpa only [seamLow, hl, hlo] using hs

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

/-- Choosing terminal5, instead of the previous terminal4, gives an actual
phase9 source with a large head and small tail for every bounded K. -/
theorem tail5_phase9_shape (K : List Nat) (hK : ∀ x ∈ K, x ≤ 18) :
    ∃ D : List Nat, D.length = K.length + 1 ∧ (∀ x ∈ D, x ≤ 18) ∧
      tailTenOut (tailOutCore 16 5 K) =
        (11 + (norm 10 K.reverse 0).2) :: (D ++ [2 + (norm 10 K 1).2]) := by
  let c := (norm 10 K 1).2
  let e := (norm 10 K.reverse 0).2
  let R := List.zipWith (· + ·) (norm 10 K 1).1 (norm 10 K.reverse 0).1.reverse
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) K 1 hK (by decide)
  have he : e ≤ 1 := norm_carry_le_one 10 (by decide) K.reverse 0
    (fun x hx => hK x (List.mem_reverse.mp hx)) (by decide)
  have hlR : R.length = K.length := by simp [R, norm_length]
  have hA : tailOutCore 16 5 K = (12 + e) :: (R ++ [10 + c]) := by
    unfold tailOutCore
    rw [List.zipWith_cons_cons, List.zipWith_append (by simp [norm_length])]
    have hm : (16 + e) % 10 = 6 + e := by omega
    change (6 + (16 + e) % 10) :: (R ++ [5 + c + 5]) = _
    rw [hm]
    rw [show 6 + (6 + e) = 12 + e by omega, show 5 + c + 5 = 10 + c by omega]
  have hbA := tailOutCore_bounded 16 5 K (by decide) hK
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
  have hlow : norm 10 (tailOutCore 16 5 K) 1 =
      ((3 + e) :: ((norm 10 R 1).1 ++ [c + d]), 1) := by
    rw [hA]
    have hd0 : (12 + e + 1) / 10 = 1 := by omega
    have hm0 : (12 + e + 1) % 10 = 3 + e := by omega
    have hd1 : (10 + c + d) / 10 = 1 := by omega
    have hm1 : (10 + c + d) % 10 = c + d := by omega
    simp only [norm, hd0, hm0, norm_append]
    change ((3 + e) :: ((norm 10 R 1).1 ++ [(10 + c + d) % 10]), (10 + c + d) / 10) = _
    rw [hd1, hm1]
  have hhigh : norm 10 (tailOutCore 16 5 K).reverse 1 =
      ((1 + c) :: ((norm 10 R.reverse 1).1 ++ [2 + e + f]), 1) := by
    rw [hA]
    have hd0 : (10 + c + 1) / 10 = 1 := by omega
    have hm0 : (10 + c + 1) % 10 = 1 + c := by omega
    have hd1 : (12 + e + f) / 10 = 1 := by omega
    have hm1 : (12 + e + f) % 10 = 2 + e + f := by omega
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.cons_append, List.nil_append]
    simp only [norm, hd0, hm0, norm_append]
    change ((1 + c) :: ((norm 10 R.reverse 1).1 ++ [(12 + e + f) % 10]), (12 + e + f) / 10) = _
    rw [hd1, hm1]
  let X := (norm 10 R 1).1 ++ [c + d]
  let Y := (2 + e + f) :: (norm 10 R.reverse 1).1.reverse
  let D := List.zipWith (· + ·) X Y
  have hX : X.length = K.length + 1 := by simp [X, norm_length, hlR]
  have hY : Y.length = K.length + 1 := by simp [Y, norm_length, hlR]
  have hform : tailTenOut (tailOutCore 16 5 K) = (11 + e) :: (D ++ [2 + c]) := by
    unfold tailTenOut
    rw [hlow, hhigh]
    simp only [Prod.fst, Prod.snd, List.reverse_cons, List.reverse_append,
      List.reverse_nil, List.cons_append, List.nil_append, List.append_assoc]
    rw [show (norm 10 R 1).1 ++ [c + d, 1] = X ++ [1] by simp [X]]
    change List.zipWith (· + ·) ((3 + e) :: (X ++ [1])) (8 :: (Y ++ [1 + c])) = _
    rw [List.zipWith_cons_cons, List.zipWith_append (hX.trans hY.symm)]
    change ((3 + e) + 8) :: (D ++ [1 + (1 + c)]) = _
    rw [show 3 + e + 8 = 11 + e by omega, show 1 + (1 + c) = 2 + c by omega]
  refine ⟨D, ?_, ?_, hform⟩
  · simp only [D, List.length_zipWith, hX, hY, Nat.min_self]
  · have hb := tailTenOut_bound _ hbA
    intro x hx
    apply hb x
    rw [hform]
    simp [hx]

theorem phase9_after_tail5 (K : List Nat) (hK : ∀ x ∈ K, x ≤ 18) :
    mwedgeOK 10 (localEdge 9 (tailTenOut (tailOutCore 16 5 K))
      (oddNineOut (tailTenOut (tailOutCore 16 5 K)))) = true := by
  obtain ⟨D, hlen, hD, hform⟩ := tail5_phase9_shape K hK
  have hc := norm_carry_le_one 10 (by decide) K 1 hK (by decide)
  have he := norm_carry_le_one 10 (by decide) K.reverse 0
    (fun x hx => hK x (List.mem_reverse.mp hx)) (by decide)
  rw [hform]
  exact phase9_head_tail_accepted _ _ D (by omega) (by omega) (by omega) hD

#print axioms phase9_head_tail_accepted
#print axioms tail5_phase9_shape
#print axioms phase9_after_tail5

end N76FlexibleCaps
