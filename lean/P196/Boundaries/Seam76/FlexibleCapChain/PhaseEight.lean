import P196.Boundaries.Seam76.FlexibleCapChain.PhaseSeven

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

private theorem zip_digit_bound (A B : List Nat)
    (hA : ∀ x ∈ A, x < 10) (hB : ∀ x ∈ B, x < 10) :
    ∀ x ∈ List.zipWith (· + ·) A B, x ≤ 18 := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp
    | cons b B =>
      intro x hx
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have ha := hA a (by simp)
        have hb := hB b (by simp)
        omega
      · exact ih B (fun v hv => hA v (by simp [hv]))
          (fun v hv => hB v (by simp [hv])) x hx

def outgoingCore (u : Nat) (K : List Nat) : List Nat :=
  List.zipWith (· + ·)
    (u % 10 :: ((norm 10 K 1).1 ++ [4 + (norm 10 K 1).2]))
    ((u + (norm 10 K.reverse 0).2) % 10 :: ((norm 10 K.reverse 0).1.reverse ++ [4]))

/-- The phase7 discarded first coefficient is17; its retained last
coefficient is exactly10, independently of the bounded middle. -/
theorem phase7_outgoing_tail (u : Nat) (K : List Nat) :
    outgoing u K = outgoingCore u K ++ [10] := by
  have hl : (u % 10 :: ((norm 10 K 1).1 ++ [4 + (norm 10 K 1).2])).length =
      ((u + (norm 10 K.reverse 0).2) % 10 ::
        ((norm 10 K.reverse 0).1.reverse ++ [4])).length := by simp [norm_length]
  unfold outgoing outgoingCore
  rw [show u % 10 :: ((norm 10 K 1).1 ++ [4 + (norm 10 K 1).2, 5]) =
      (u % 10 :: ((norm 10 K 1).1 ++ [4 + (norm 10 K 1).2])) ++ [5] by simp]
  rw [show (u + (norm 10 K.reverse 0).2) % 10 :: ((norm 10 K.reverse 0).1.reverse ++ [4, 5]) =
      ((u + (norm 10 K.reverse 0).2) % 10 :: ((norm 10 K.reverse 0).1.reverse ++ [4])) ++ [5] by simp]
  rw [List.zipWith_append hl]
  rfl

private theorem outgoingCore_bound (u : Nat) (K : List Nat)
    (hK : ∀ x ∈ K, x ≤ 18) : ∀ x ∈ outgoingCore u K, x ≤ 18 := by
  have hc := norm_carry_le_one 10 (by decide) K 1 hK (by decide)
  apply zip_digit_bound
  · intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact Nat.mod_lt _ (by decide)
    · exact norm_digit_lt 10 (by decide) K 1 x hx
    · omega
  · intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact Nat.mod_lt _ (by decide)
    · exact norm_digit_lt 10 (by decide) K.reverse 0 x (List.mem_reverse.mp hx)
    · decide

private theorem phase8_frame :
    lowInlet 8 = 1 ∧ highInlet 8 0 = 0 ∧ seamMove 8 = 0 ∧
      lowHead 8 1 = [5] ∧ highLeft 8 0 = [7] ∧ highLeft 8 1 = [8] ∧
      highRight 8 1 = [] ∧ prefixMatches 8 0 ∧ prefixMatches 8 1 ∧
      suffixMatches 8 1 ∧ targetLeft 8 = [] ∧ targetRight 8 = [5] := by
  have h := frames_checked ⟨8, by decide⟩
  refine ⟨congrArg Frame.lowIn h, congrArg Frame.highIn h, congrArg Frame.move h,
    congrArg Frame.lowHead1 h, congrArg Frame.highLeft0 h, congrArg Frame.highLeft1 h,
    congrArg Frame.highRight1 h, ?_, ?_, ?_, congrArg Frame.targetLeft h, congrArg Frame.targetRight h⟩
  · exact of_decide_eq_true (congrArg Frame.prefix0 h)
  · exact of_decide_eq_true (congrArg Frame.prefix1 h)
  · exact of_decide_eq_true (congrArg Frame.suffix1 h)

private theorem tail10_low (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    norm 10 (A ++ [10]) 1 =
      ((norm 10 A 1).1 ++ [(norm 10 A 1).2], 1) := by
  have hc := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have hd : (10 + (norm 10 A 1).2) / 10 = 1 := by omega
  have hm : (10 + (norm 10 A 1).2) % 10 = (norm 10 A 1).2 := by omega
  rw [norm_append]
  simp only [norm, hd, hm]

private theorem tail10_high (A : List Nat) :
    norm 10 (A ++ [10]).reverse 0 =
      ([0] ++ (norm 10 A.reverse 1).1, (norm 10 A.reverse 1).2) := by
  simp [List.reverse_append, norm_append, norm]

def tailTenOut (A : List Nat) : List Nat :=
  List.zipWith (· + ·)
    ((norm 10 A 1).1 ++ [(norm 10 A 1).2])
    ((7 + (norm 10 A.reverse 1).2) :: (norm 10 A.reverse 1).1.reverse)

theorem tailTenOut_length (A : List Nat) : (tailTenOut A).length = A.length + 1 := by
  simp [tailTenOut, norm_length]

/-- At the actual phase8 frame, a final coefficient10 suffices for the
right border; both possible actual high exits satisfy the left border. -/
theorem phase8_tail10_accepted (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    mwedgeOK 10 (localEdge 8 (A ++ [10]) (tailTenOut A)) = true := by
  obtain ⟨hl, hh, hm, hlh, hhl0, hhl1, hhr, hp0, hp1, hs, htl, htr⟩ := phase8_frame
  have hc := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hc01 : (norm 10 A.reverse 1).2 = 0 ∨ (norm 10 A.reverse 1).2 = 1 := by omega
  have hleft : highLeft 8 (norm 10 A.reverse 1).2 = [7 + (norm 10 A.reverse 1).2] := by
    rcases hc01 with hc | hc
    · simp only [hc, hhl0]
    · simp only [hc, hhl1]
  have hp : prefixMatches 8 (norm 10 A.reverse 1).2 := by
    rcases hc01 with hc | hc
    · simpa only [hc] using hp0
    · simpa only [hc] using hp1
  have hb : ∀ x ∈ A ++ [10], x ≤ 18 := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl
    · exact hA x hx
    · decide
  have hlen : ((norm 10 A 1).1 ++ [(norm 10 A 1).2]).length =
      ((7 + (norm 10 A.reverse 1).2) :: (norm 10 A.reverse 1).1.reverse).length := by
    simp [norm_length]
  have hw : middleWindow 8 (A ++ [10]) = tailTenOut A ++ [5] := by
    unfold middleWindow middleOut
    simp only [seamLow, seamHigh, hl, hh, tail10_low A hA, tail10_high,
      Prod.fst, Prod.snd, hlh, hleft, hhr, List.append_nil]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [show (norm 10 A 1).1 ++ [(norm 10 A 1).2] ++ [5] =
        ((norm 10 A 1).1 ++ [(norm 10 A 1).2]) ++ [5] by rfl]
    rw [show [7 + (norm 10 A.reverse 1).2] ++ ((norm 10 A.reverse 1).1.reverse ++ [0]) =
        ((7 + (norm 10 A.reverse 1).2) :: (norm 10 A.reverse 1).1.reverse) ++ [0] by rfl]
    rw [List.zipWith_append hlen]
    rfl
  apply (localEdge_iff_window_variable 8 (by decide) _ _ hb).mpr
  change prefixMatches 8 (seamHigh 8 (A ++ [10])).2 ∧
    middleWindow 8 (A ++ [10]) = targetMiddle 8 (tailTenOut A) ∧
    suffixMatches 8 (seamLow 8 (A ++ [10])).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [seamHigh, hh, tail10_high, Prod.snd] using hp
  · simpa only [targetMiddle, htl, htr, List.nil_append] using hw
  · simpa only [seamLow, hl, tail10_low A hA, Prod.snd] using hs

/-- The full phase7 output continues through the next original edge for
every bounded K. The retained coefficient10 is checked, not discarded. -/
theorem phase8_after_phase7 (u : Nat) (K : List Nat) (hK : ∀ x ∈ K, x ≤ 18) :
    mwedgeOK 10 (localEdge 8 (outgoing u K) (tailTenOut (outgoingCore u K))) = true := by
  rw [phase7_outgoing_tail]
  exact phase8_tail10_accepted _ (outgoingCore_bound u K hK)

#print axioms phase7_outgoing_tail
#print axioms tailTenOut_length
#print axioms phase8_tail10_accepted
#print axioms phase8_after_phase7

end N76FlexibleCaps
