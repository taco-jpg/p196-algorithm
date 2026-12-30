import P196.SeamPeriod76.TerminalFiveFourEdgeChain.PhaseNine

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- The inner right reset is1; the previous three-edge construction used0. -/
def repairedSource (M : List Nat) : List Nat := word 7 1 8 1 4 M

private theorem frame6 :
    lowInlet 6 = 0 ∧ highInlet 6 0 = 1 ∧
      lowHead 6 0 = [0] ∧ highLeft 6 0 = [1] ∧ highRight 6 0 = [] ∧
      prefixMatches 6 0 ∧ suffixMatches 6 0 ∧
      targetLeft 6 = [] ∧ targetRight 6 = [5] := by
  have h := frames_checked ⟨6, by decide⟩
  refine ⟨congrArg Frame.lowIn h, congrArg Frame.highIn h,
    congrArg Frame.lowHead0 h, congrArg Frame.highLeft0 h, congrArg Frame.highRight0 h,
    ?_, ?_, congrArg Frame.targetLeft h, congrArg Frame.targetRight h⟩
  · exact of_decide_eq_true (congrArg Frame.prefix0 h)
  · exact of_decide_eq_true (congrArg Frame.suffix0 h)

/-- The complete first successor ends in5 and enters the adjustable
phase7 interface. The middle is constructed from the two actual norms. -/
theorem phase6_tail1_bridge (M : List Nat) (hM : ∀ x ∈ M, x ≤ 18) :
    ∃ K : List Nat, K.length = M.length + 1 ∧ (∀ x ∈ K, x ≤ 18) ∧
      mwedgeOK 10 (localEdge 6 (repairedSource M) (incomingTail 16 5 K)) = true := by
  obtain ⟨hl, hh, hlh, hhl, hhr, hp, hs, htl, htr⟩ := frame6
  let L := (norm 10 M 1).1
  let c := (norm 10 M 1).2
  let H := (norm 10 M.reverse 0).1.reverse
  let e := (18 + (norm 10 M.reverse 0).2) % 10
  let A := L ++ [1 + c]
  let B := e :: H
  let K := List.zipWith (· + ·) A B
  have hA : A.length = M.length + 1 := by simp [A, L, norm_length]
  have hB : B.length = M.length + 1 := by simp [B, H, norm_length]
  have hK : K.length = M.length + 1 := by
    simp only [K, List.length_zipWith, hA, hB, Nat.min_self]
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) M 1 hM (by decide)
  have hAd : ∀ x ∈ A, x < 10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) M 1 x hx
    · have hx' : x = 1 + c := List.mem_singleton.mp hx
      omega
  have hBd : ∀ x ∈ B, x < 10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ (by decide)
    · exact norm_digit_lt 10 (by decide) M.reverse 0 x (List.mem_reverse.mp hx)
  have hKb : ∀ x ∈ K, x ≤ 18 := by
    intro x hx
    change x ∈ List.zipWith (· + ·) A B at hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have ha' := hAd a ha
    have hb' := hBd b hb
    change a+b=x at hx
    omega
  have hlow := low_norm 7 1 8 1 4 0 M (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hM
  have hhigh := high_norm 7 1 8 1 4 1 M (by decide)
    (by decide) (by decide) (by decide) hM
  have hwindow : middleWindow 6 (repairedSource M) =
      [8,16] ++ (K ++ [5,5]) := by
    unfold middleWindow middleOut
    simp only [repairedSource, seamLow, seamHigh, hl, hh, hlow, hhigh,
      Prod.fst, Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [4,0]) (l₂' := [1,5]) (hA.trans hB.symm)
    simpa [hlh, hhl, hhr, A, B, L, H, c, e, K,
      List.reverse_append, List.append_assoc] using hz
  refine ⟨K, hK, hKb, ?_⟩
  have hQ : ∀ x ∈ repairedSource M, x ≤ 18 :=
    word_bound 7 1 8 1 4 M (by decide) (by decide) (by decide) (by decide) (by decide) hM
  apply (localEdge_iff_window_variable 6 (by decide) _ _ hQ).mpr
  change prefixMatches 6 (seamHigh 6 (repairedSource M)).2 ∧
    middleWindow 6 (repairedSource M) = targetMiddle 6 (incomingTail 16 5 K) ∧
    suffixMatches 6 (seamLow 6 (repairedSource M)).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [repairedSource, seamHigh, hh, hhigh, Prod.snd] using hp
  · simpa only [targetMiddle, htl, htr, incomingTail, List.nil_append,
      List.append_assoc, List.cons_append] using hwindow
  · simpa only [repairedSource, seamLow, hl, hlow, Prod.snd] using hs

/-- Four consecutive original checks, with a common fully specified middle
word at every junction. There is no return or long-run assertion. -/
theorem four_original_edges (M : List Nat) (hM : ∀ x ∈ M, x ≤ 18) :
    ∃ K : List Nat, K.length = M.length + 1 ∧ (∀ x ∈ K, x ≤ 18) ∧
      mwedgeOK 10 (localEdge 6 (repairedSource M) (incomingTail 16 5 K)) = true ∧
      mwedgeOK 10 (localEdge 7 (incomingTail 16 5 K) (tailOut 16 5 K)) = true ∧
      mwedgeOK 10 (localEdge 8 (tailOut 16 5 K) (tailTenOut (tailOutCore 16 5 K))) = true ∧
      mwedgeOK 10 (localEdge 9 (tailTenOut (tailOutCore 16 5 K))
        (oddNineOut (tailTenOut (tailOutCore 16 5 K)))) = true := by
  obtain ⟨K,hK,hKb,h6⟩ := phase6_tail1_bridge M hM
  exact ⟨K,hK,hKb,h6,
    phase7_tail_accepted 16 5 K (by decide) (by decide) (by decide) hKb,
    phase8_after_tail 16 5 K (by decide) hKb, phase9_after_tail5 K hKb⟩

theorem four_edges_width18 (M : List Nat) (hM : ∀ x ∈ M, x ≤ 18)
    (hlen : M.length = 14) :
    ∃ K : List Nat,
      mwedgeOK 10 (localEdge 6 (repairedSource M) (incomingTail 16 5 K)) = true ∧
      mwedgeOK 10 (localEdge 7 (incomingTail 16 5 K) (tailOut 16 5 K)) = true ∧
      mwedgeOK 10 (localEdge 8 (tailOut 16 5 K) (tailTenOut (tailOutCore 16 5 K))) = true ∧
      mwedgeOK 10 (localEdge 9 (tailTenOut (tailOutCore 16 5 K))
        (oddNineOut (tailTenOut (tailOutCore 16 5 K)))) = true ∧
      (repairedSource M).length = 18 ∧ (incomingTail 16 5 K).length = 18 ∧
      (tailOut 16 5 K).length = 18 ∧ (tailTenOut (tailOutCore 16 5 K)).length = 18 ∧
      (oddNineOut (tailTenOut (tailOutCore 16 5 K))).length = 18 := by
  obtain ⟨K,hK,hKb,h6,h7,h8,h9⟩ := four_original_edges M hM
  have hK15 : K.length = 15 := by omega
  obtain ⟨w7,w8,w9⟩ := adjustable_width18 16 5 K hK15
  have w6 : (repairedSource M).length = 18 := by
    rw [repairedSource, word_length, hlen]
  have w10 := accepted_width_eq 9 (by decide) _ _ h9
  exact ⟨K,h6,h7,h8,h9,w6,w7,w8,w9,w10.trans w9⟩

#print axioms phase6_tail1_bridge
#print axioms four_original_edges
#print axioms four_edges_width18

end N76FlexibleCaps
