import P196.Boundaries.V3Junctions.FiniteReturnBridge.Definitions

/-! Exact central protection for one ordinary decimal reverse-and-add step.
The canonical digit identity is an explicit premise.  The resulting equality
is an equality of complete coefficient words, including both outer sides. -/
namespace V3FiniteReturnBridge
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield

private theorem pairs_trimmed_frame (X D H : List Nat) (g : Nat)
    (hlen : X.length = H.length) (hD : 2 ≤ D.length) :
    ∃ A, A.length = X.length + 1 ∧
      pairs (if g = 0 then X ++ D ++ H else (X ++ D ++ H) ++ [1]) =
        frame A (pairs (if g = 0 then D.tail.dropLast else D.tail)) := by
  cases D with
  | nil => simp at hD
  | cons d E =>
    by_cases hg : g = 0
    · have hE : E ≠ [] := by
        intro he
        simp [he] at hD
      let z := E.getLast hE
      have he : E.dropLast ++ [z] = E := List.dropLast_concat_getLast hE
      have hs : X ++ (d :: E) ++ H =
          (X ++ [d]) ++ E.dropLast ++ ([z] ++ H) := by
        calc
          X ++ (d :: E) ++ H = X ++ (d :: (E.dropLast ++ [z])) ++ H :=
            congrArg (fun T => X ++ (d :: T) ++ H) he.symm
          _ = (X ++ [d]) ++ E.dropLast ++ ([z] ++ H) := by
            simp only [List.append_assoc, List.cons_append, List.singleton_append,
              List.nil_append]
      have hlen' : (X ++ [d]).length = ([z] ++ H).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      refine ⟨List.zipWith (· + ·) (X ++ [d]) ([z] ++ H).reverse, ?_, ?_⟩
      · simp only [List.length_zipWith, List.length_reverse, ← hlen', Nat.min_self,
          List.length_append, List.length_singleton]
      · simp only [if_pos hg, List.tail_cons]
        rw [hs, pairs_frame (X ++ [d]) E.dropLast ([z] ++ H) hlen']
    · have hs : (X ++ (d :: E) ++ H) ++ [1] =
          (X ++ [d]) ++ E ++ (H ++ [1]) := by
        simp only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append]
      have hlen' : (X ++ [d]).length = (H ++ [1]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      refine ⟨List.zipWith (· + ·) (X ++ [d]) (H ++ [1]).reverse, ?_, ?_⟩
      · simp only [List.length_zipWith, List.length_reverse, ← hlen', Nat.min_self,
          List.length_append, List.length_singleton]
      · simp only [if_neg hg, List.tail_cons]
        rw [hs, pairs_frame (X ++ [d]) E (H ++ [1]) hlen']

/-- Once the first normalized central digit is absorbed into the exterior,
the protected central daughter is independent of the actual binary inlet.
The exterior grows by exactly one coefficient on each side. -/
theorem central_frame_step (A R : List Nat) (g : Nat)
    (hA : ∀ v ∈ A, v ≤ 18) (hRlen : 2 ≤ R.length)
    (htails : (norm 10 R 0).1.tail = (norm 10 R 1).1.tail)
    (hcanon : digits 10 (val 10 (frame A R)) =
      if g = 0 then (norm 10 (frame A R) 0).1
      else (norm 10 (frame A R) 0).1 ++ [1]) :
    ∃ A', A'.length = A.length + 1 ∧
      wordStep (frame A R) = frame A' (coreStep g R) := by
  let X := (norm 10 A 0).1
  let c := (norm 10 A 0).2
  let D := (norm 10 R c).1
  let H := (norm 10 A.reverse (norm 10 R c).2).1
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) A 0 hA (by decide)
  have htail : D.tail = (norm 10 R 0).1.tail := by
    rcases (by omega : c = 0 ∨ c = 1) with h0 | h1
    · simp only [D, h0]
    · simpa only [D, h1] using htails.symm
  have hXlen : X.length = A.length := norm_length 10 A 0
  have hHlen : H.length = A.length := by
    simp only [H, norm_length, List.length_reverse]
  have hDlen : D.length = R.length := norm_length 10 R c
  have hn : (norm 10 (frame A R) 0).1 = X ++ D ++ H := by
    simp only [frame, norm_append, X, D, H, c]
  obtain ⟨A', hlen, he⟩ := pairs_trimmed_frame X D H g
    (hXlen.trans hHlen.symm) (by omega)
  refine ⟨A', hlen.trans (by omega), ?_⟩
  unfold wordStep
  rw [hcanon, hn, he]
  simp only [coreStep, htail]

#print axioms central_frame_step
end V3FiniteReturnBridge
