import P196.Boundaries.Seam76.ResetCaps.CapAcceptance

/-! A different actual phase6 source feeds the wider phase7 cap interface.
The complete successor, including its final coefficient, is retained. -/
namespace N228GuardedCaps.FlexibleBridge

open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76Construction.WidthFour

set_option Elab.async false

private theorem phase6_frame :
    lowInlet 6 = 0 ∧ highInlet 6 0 = 1 ∧ seamMove 6 = 0 ∧
      lowHead 6 0 = [0] ∧ highLeft 6 0 = [1] ∧ highRight 6 0 = [] := by
  have h := frames_checked ⟨6, by decide⟩
  exact ⟨congrArg Frame.lowIn h, congrArg Frame.highIn h,
    congrArg Frame.move h, congrArg Frame.lowHead0 h,
    congrArg Frame.highLeft0 h, congrArg Frame.highRight0 h⟩

private theorem alternative_phase6_facts : CapFacts (actualFrame 6) 7 1 4 := by
  rw [frames_checked ⟨6, by decide⟩]
  decide +kernel

theorem alternative_phase6_accepted (M : List Nat) (hM : ∀ v ∈ M, v ≤ 18) :
    mwedgeOK 10 (localEdge 6 (cappedWord 7 1 4 M)
      (nextSeam 6 (cappedWord 7 1 4 M))) = true :=
  capped_original_accepted 6 7 1 4 (by decide) M alternative_phase6_facts hM

/-- An explicit bounded middle of length one more than M describes the
entire actual successor. Its final4 is preserved, not discarded as a guard. -/
theorem alternative_phase6_successor (M : List Nat) (hM : ∀ v ∈ M, v ≤ 18) :
    ∃ K : List Nat, K.length = M.length + 1 ∧
      (∀ v ∈ K, v ≤ 18) ∧
      nextSeam 6 (cappedWord 7 1 4 M) = [8,16] ++ (K ++ [4]) := by
  obtain ⟨hl, hh, hm, ha, hp, hr⟩ := phase6_frame
  let L := (norm 10 M 1).1
  let c := (norm 10 M 1).2
  let H := (norm 10 M.reverse 0).1.reverse
  let e := (18 + (norm 10 M.reverse 0).2) % 10
  let A := L ++ [c]
  let B := e :: H
  let K := List.zipWith (· + ·) A B
  have hL : L.length = M.length := norm_length 10 M 1
  have hH : H.length = M.length := by simp [H, norm_length]
  have hA : A.length = M.length + 1 := by simp [A, hL]
  have hB : B.length = M.length + 1 := by simp [B, hH]
  have hK : K.length = M.length + 1 := by
    simp only [K, List.length_zipWith, hA, hB, Nat.min_self]
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) M 1 hM (by decide)
  have hAd : ∀ v ∈ A, v < 10 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact norm_digit_lt 10 (by decide) M 1 v hv
    · have heq : v = c := by simpa only [List.mem_singleton] using hv
      omega
  have hBd : ∀ v ∈ B, v < 10 := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.mod_lt _ (by decide)
    · exact norm_digit_lt 10 (by decide) M.reverse 0 v (List.mem_reverse.mp hv)
  have hKb : ∀ v ∈ K, v ≤ 18 := by
    intro v hv
    change v ∈ List.zipWith (· + ·) A B at hv
    rw [← List.map_uncurry_zip_eq_zipWith] at hv
    obtain ⟨⟨a,b⟩, hab, hv⟩ := List.mem_map.mp hv
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have had := hAd a ha
    have hbd := hBd b hb
    change a+b=v at hv
    omega
  have hlow := capped_low_norm 7 1 4 0 M (by decide) (by decide)
    (by decide) (by decide) hM
  have hhigh := capped_high_norm 7 1 4 1 M (by decide) (by decide) hM
  have hwindow : middleWindow 6 (cappedWord 7 1 4 M) =
      [8,16] ++ (K ++ [4,5]) := by
    unfold middleWindow middleOut
    simp only [seamLow, seamHigh, hl, hh, hlow, hhigh, Prod.fst, Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [4,0]) (l₂' := [0,5]) (hA.trans hB.symm)
    simpa [highExit, ha, hp, hr, A, B, L, H, c, e, K,
      List.reverse_append, List.append_assoc] using hz
  refine ⟨K,hK,hKb,?_⟩
  unfold nextSeam
  rw [hwindow,hm,List.drop_zero]
  have hlen : ([8,16] ++ (K ++ [4])).length = (cappedWord 7 1 4 M).length := by
    simp [hK,cappedWord_length]
  have ht := List.take_left' (l₁ := [8,16] ++ (K ++ [4]))
    (l₂ := [5]) hlen
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using ht

#print axioms alternative_phase6_accepted
#print axioms alternative_phase6_successor
end N228GuardedCaps.FlexibleBridge
