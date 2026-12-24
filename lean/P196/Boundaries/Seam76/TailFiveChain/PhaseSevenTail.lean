import P196.Boundaries.Seam76.FlexibleCapChain.PhaseEight

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- The terminal digit is now adjustable; the earlier incoming word is z=4. -/
def incomingTail (u z : Nat) (K : List Nat) : List Nat := [8, u] ++ (K ++ [z])

private theorem low_tail (u z : Nat) (K : List Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 18) (hz : z ≤ 8) (hK : ∀ x ∈ K, x ≤ 18) :
    norm 10 (incomingTail u z K) 0 =
      ([8, u % 10] ++ ((norm 10 K 1).1 ++ [z + (norm 10 K 1).2]), 0) := by
  have hu : u / 10 = 1 := by omega
  have hp : norm 10 [8, u] 0 = ([8, u % 10], 1) := by simp [norm, hu]
  have hc := norm_carry_le_one 10 (by decide) K 1 hK (by decide)
  have hd : (z + (norm 10 K 1).2) / 10 = 0 := by omega
  have hm : (z + (norm 10 K 1).2) % 10 = z + (norm 10 K 1).2 := by omega
  rw [incomingTail, norm_append, hp]
  simp only [Prod.fst, Prod.snd]
  rw [norm_append]
  simp only [norm, hd, hm]

private theorem high_tail (u z : Nat) (K : List Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 18) (hz : z ≤ 8) (hK : ∀ x ∈ K, x ≤ 18) :
    norm 10 (incomingTail u z K).reverse 0 =
      ([z] ++ ((norm 10 K.reverse 0).1 ++ [(u + (norm 10 K.reverse 0).2) % 10, 9]), 0) := by
  have hc := norm_carry_le_one 10 (by decide) K.reverse 0
    (fun x hx => hK x (List.mem_reverse.mp hx)) (by decide)
  have hd : (u + (norm 10 K.reverse 0).2) / 10 = 1 := by omega
  have hzdiv : z / 10 = 0 := by omega
  have hzmod : z % 10 = z := by omega
  have ht : norm 10 [u, 8] (norm 10 K.reverse 0).2 =
      ([(u + (norm 10 K.reverse 0).2) % 10, 9], 0) := by simp [norm, hd]
  have hr : (incomingTail u z K).reverse = [z] ++ (K.reverse ++ [u, 8]) := by
    simp [incomingTail, List.reverse_append, List.append_assoc]
  rw [hr, norm_append]
  simp only [norm, Nat.add_zero, hzdiv, hzmod, Prod.fst, Prod.snd]
  rw [norm_append, ht]

private theorem frame7 :
    lowInlet 7 = 0 ∧ highInlet 7 0 = 0 ∧
      lowHead 7 0 = [5] ∧ highLeft 7 0 = [] ∧ highRight 7 0 = [5] ∧
      prefixMatches 7 0 ∧ suffixMatches 7 0 ∧
      targetLeft 7 = [17] ∧ targetRight 7 = [] := by
  have h := frames_checked ⟨7, by decide⟩
  refine ⟨congrArg Frame.lowIn h, congrArg Frame.highIn h,
    congrArg Frame.lowHead0 h, congrArg Frame.highLeft0 h, congrArg Frame.highRight0 h,
    ?_, ?_, congrArg Frame.targetLeft h, congrArg Frame.targetRight h⟩
  · exact of_decide_eq_true (congrArg Frame.prefix0 h)
  · exact of_decide_eq_true (congrArg Frame.suffix0 h)

def tailOutCore (u z : Nat) (K : List Nat) : List Nat :=
  List.zipWith (· + ·)
    (u % 10 :: ((norm 10 K 1).1 ++ [z + (norm 10 K 1).2]))
    ((u + (norm 10 K.reverse 0).2) % 10 :: ((norm 10 K.reverse 0).1.reverse ++ [z]))

def tailOut (u z : Nat) (K : List Nat) : List Nat := tailOutCore u z K ++ [10]

/-- Exact original phase7 acceptance with the adjustable last coefficient.
The successor's final10 is the retained outer window coefficient. -/
theorem phase7_tail_accepted (u z : Nat) (K : List Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 18) (hz : z ≤ 8) (hK : ∀ x ∈ K, x ≤ 18) :
    mwedgeOK 10 (localEdge 7 (incomingTail u z K) (tailOut u z K)) = true := by
  obtain ⟨hl, hh, hlh, hhl, hhr, hp, hs, htl, htr⟩ := frame7
  have hlo := low_tail u z K hu0 hu1 hz hK
  have hhi := high_tail u z K hu0 hu1 hz hK
  have hb : ∀ x ∈ incomingTail u z K, x ≤ 18 := by
    intro x hx
    simp only [incomingTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx | rfl
    · decide
    · exact hu1
    · exact hK x hx
    · omega
  have hlen : (u % 10 :: ((norm 10 K 1).1 ++ [z + (norm 10 K 1).2])).length =
      ((u + (norm 10 K.reverse 0).2) % 10 :: ((norm 10 K.reverse 0).1.reverse ++ [z])).length :=
    by simp [norm_length]
  have hw : middleWindow 7 (incomingTail u z K) = 17 :: tailOut u z K := by
    unfold middleWindow middleOut
    simp only [seamLow, seamHigh, hl, hh, hlo, hhi, Prod.fst, Prod.snd, hlh, hhl, hhr]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, List.cons_append, List.zipWith_cons_cons]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [5]) (l₂' := [5]) hlen
    simpa only [tailOut, tailOutCore, List.append_assoc, List.cons_append,
      List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left] using congrArg (List.cons 17) hz
  apply (localEdge_iff_window_variable 7 (by decide) _ _ hb).mpr
  change prefixMatches 7 (seamHigh 7 (incomingTail u z K)).2 ∧
    middleWindow 7 (incomingTail u z K) = targetMiddle 7 (tailOut u z K) ∧
    suffixMatches 7 (seamLow 7 (incomingTail u z K)).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [seamHigh, hh, hhi, Prod.snd] using hp
  · simpa only [targetMiddle, htl, htr, List.append_nil, List.cons_append, List.nil_append] using hw
  · simpa only [seamLow, hl, hlo, Prod.snd] using hs

theorem tailOutCore_bounded (u z : Nat) (K : List Nat) (hz : z ≤ 8)
    (hK : ∀ x ∈ K, x ≤ 18) : ∀ x ∈ tailOutCore u z K, x ≤ 18 := by
  have hc := norm_carry_le_one 10 (by decide) K 1 hK (by decide)
  have hl : ∀ x ∈ u % 10 :: ((norm 10 K 1).1 ++ [z + (norm 10 K 1).2]), x < 10 := by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact Nat.mod_lt _ (by decide)
    · exact norm_digit_lt 10 (by decide) K 1 x hx
    · omega
  have hr : ∀ x ∈ (u + (norm 10 K.reverse 0).2) % 10 :: ((norm 10 K.reverse 0).1.reverse ++ [z]), x < 10 := by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact Nat.mod_lt _ (by decide)
    · exact norm_digit_lt 10 (by decide) K.reverse 0 x (List.mem_reverse.mp hx)
    · omega
  intro x hx
  change x ∈ List.zipWith (· + ·) _ _ at hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := hl a ha
  have hb' := hr b hb
  change a+b=x at hx
  omega

theorem phase8_after_tail (u z : Nat) (K : List Nat) (hz : z ≤ 8)
    (hK : ∀ x ∈ K, x ≤ 18) :
    mwedgeOK 10 (localEdge 8 (tailOut u z K) (tailTenOut (tailOutCore u z K))) = true :=
  phase8_tail10_accepted _ (tailOutCore_bounded u z K hz hK)

theorem adjustable_width18 (u z : Nat) (K : List Nat) (hlen : K.length = 15) :
    (incomingTail u z K).length = 18 ∧ (tailOut u z K).length = 18 ∧
      (tailTenOut (tailOutCore u z K)).length = 18 := by
  have hcore : (tailOutCore u z K).length = K.length + 2 := by
    simp [tailOutCore, norm_length]
  simp only [incomingTail, tailOut, tailTenOut_length, List.length_append,
    List.length_cons, List.length_nil, hcore, hlen]
  decide

#print axioms phase7_tail_accepted
#print axioms tailOutCore_bounded
#print axioms phase8_after_tail
#print axioms adjustable_width18

end N76FlexibleCaps
