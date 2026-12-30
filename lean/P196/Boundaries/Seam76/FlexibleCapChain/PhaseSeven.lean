import P196.Boundaries.Seam76.FlexibleCapChain.FlexibleNorm

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

def incoming (u : Nat) (K : List Nat) : List Nat := [8, u] ++ (K ++ [4])

private theorem incoming_bound (u : Nat) (K : List Nat) (hu : u ≤ 18)
    (hK : ∀ x ∈ K, x ≤ 18) : ∀ x ∈ incoming u K, x ≤ 18 := by
  intro x hx
  simp only [incoming, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl) | hx | rfl
  · decide
  · exact hu
  · exact hK x hx
  · decide

private theorem incoming_low (u : Nat) (K : List Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 18) (hK : ∀ x ∈ K, x ≤ 18) :
    norm 10 (incoming u K) 0 =
      ([8, u % 10] ++ ((norm 10 K 1).1 ++ [4 + (norm 10 K 1).2]), 0) := by
  have hu : u / 10 = 1 := by omega
  have hp : norm 10 [8, u] 0 = ([8, u % 10], 1) := by simp [norm, hu]
  have hc := norm_carry_le_one 10 (by decide) K 1 hK (by decide)
  have hd : (4 + (norm 10 K 1).2) / 10 = 0 := by omega
  have hm : (4 + (norm 10 K 1).2) % 10 = 4 + (norm 10 K 1).2 := by omega
  have ht : norm 10 [4] (norm 10 K 1).2 = ([4 + (norm 10 K 1).2], 0) := by
    simp only [norm, hd, hm]
  rw [incoming, norm_append, hp]
  simp only [Prod.fst, Prod.snd]
  rw [norm_append, ht]

private theorem incoming_high (u : Nat) (K : List Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 18) (hK : ∀ x ∈ K, x ≤ 18) :
    norm 10 (incoming u K).reverse 0 =
      ([4] ++ ((norm 10 K.reverse 0).1 ++ [(u + (norm 10 K.reverse 0).2) % 10, 9]), 0) := by
  have hc := norm_carry_le_one 10 (by decide) K.reverse 0
    (fun x hx => hK x (List.mem_reverse.mp hx)) (by decide)
  have hd : (u + (norm 10 K.reverse 0).2) / 10 = 1 := by omega
  have ht : norm 10 [u, 8] (norm 10 K.reverse 0).2 =
      ([(u + (norm 10 K.reverse 0).2) % 10, 9], 0) := by simp [norm, hd]
  have hr : (incoming u K).reverse = [4] ++ (K.reverse ++ [u, 8]) := by
    simp [incoming, List.reverse_append, List.append_assoc]
  rw [hr, norm_append]
  change (([4] ++ (norm 10 (K.reverse ++ [u, 8]) 0).1),
    (norm 10 (K.reverse ++ [u, 8]) 0).2) = _
  rw [norm_append, ht]

private theorem phase7_frame :
    lowInlet 7 = 0 ∧ highInlet 7 0 = 0 ∧ seamMove 7 = 1 ∧
      lowHead 7 0 = [5] ∧ highLeft 7 0 = [] ∧ highRight 7 0 = [5] ∧
      prefixMatches 7 0 ∧ suffixMatches 7 0 ∧
      targetLeft 7 = [17] ∧ targetRight 7 = [] := by
  have h := frames_checked ⟨7, by decide⟩
  refine ⟨congrArg Frame.lowIn h, congrArg Frame.highIn h, congrArg Frame.move h,
    congrArg Frame.lowHead0 h, congrArg Frame.highLeft0 h, congrArg Frame.highRight0 h,
    ?_, ?_, congrArg Frame.targetLeft h, congrArg Frame.targetRight h⟩
  · exact of_decide_eq_true (congrArg Frame.prefix0 h)
  · exact of_decide_eq_true (congrArg Frame.suffix0 h)

def outgoing (u : Nat) (K : List Nat) : List Nat :=
  List.zipWith (· + ·)
    (u % 10 :: ((norm 10 K 1).1 ++ [4 + (norm 10 K 1).2, 5]))
    ((u + (norm 10 K.reverse 0).2) % 10 :: ((norm 10 K.reverse 0).1.reverse ++ [4, 5]))

private theorem outgoing_length (u : Nat) (K : List Nat) :
    (outgoing u K).length = K.length + 3 := by
  simp [outgoing, norm_length]

/-- Actual normalizations give the moving-cut coefficient17 and the entire
remaining window. No next-phase cap or acceptance is a hypothesis. -/
theorem phase7_complete_window (u : Nat) (K : List Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 18) (hK : ∀ x ∈ K, x ≤ 18) :
    middleWindow 7 (incoming u K) = 17 :: outgoing u K := by
  obtain ⟨hl, hh, hm, hlh, hhl, hhr, hp, hs, htl, htr⟩ := phase7_frame
  have hlo := incoming_low u K hu0 hu1 hK
  have hhi := incoming_high u K hu0 hu1 hK
  unfold middleWindow middleOut
  simp only [seamLow, seamHigh, hl, hh, hlo, hhi, Prod.fst, Prod.snd, hlh, hhl, hhr]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.cons_append, List.zipWith_cons_cons]
  rfl

/-- The phase7 moving cut accepts every such bounded middle word. The
source's high and low exits are both zero, proved by normalization. -/
theorem phase7_accepted (u : Nat) (K : List Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 18) (hK : ∀ x ∈ K, x ≤ 18) :
    mwedgeOK 10 (localEdge 7 (incoming u K) (outgoing u K)) = true := by
  obtain ⟨hl, hh, hm, hlh, hhl, hhr, hp, hs, htl, htr⟩ := phase7_frame
  have hlo := incoming_low u K hu0 hu1 hK
  have hhi := incoming_high u K hu0 hu1 hK
  apply (localEdge_iff_window_variable 7 (by decide) _ _ (incoming_bound u K hu1 hK)).mpr
  change prefixMatches 7 (seamHigh 7 (incoming u K)).2 ∧
    middleWindow 7 (incoming u K) = targetMiddle 7 (outgoing u K) ∧
    suffixMatches 7 (seamLow 7 (incoming u K)).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [seamHigh, hh, hhi, Prod.snd] using hp
  · rw [phase7_complete_window u K hu0 hu1 hK]
    simp only [targetMiddle, htl, htr, List.append_nil, List.cons_append, List.nil_append]
  · simpa only [seamLow, hl, hlo, Prod.snd] using hs

theorem phase7_next_formula (u : Nat) (K : List Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 18) (hK : ∀ x ∈ K, x ≤ 18) :
    nextSeam 7 (incoming u K) = outgoing u K :=
  ((accepted_iff_nextSeam 7 (by decide) _ _).mp (phase7_accepted u K hu0 hu1 hK)).2.symm

theorem phase7_width18 (u : Nat) (K : List Nat) (hlen : K.length = 15) :
    (incoming u K).length = 18 ∧ (outgoing u K).length = 18 := by
  constructor
  · simp [incoming, hlen]
  · rw [outgoing_length, hlen]

#print axioms phase7_complete_window
#print axioms phase7_accepted
#print axioms phase7_next_formula
#print axioms phase7_width18

end N76FlexibleCaps
